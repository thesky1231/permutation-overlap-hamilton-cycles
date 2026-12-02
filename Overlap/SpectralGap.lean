import Overlap.SpreadUpper

/-! Strict contraction on the nonconstant part of the overlap transition.
The proof uses only positivity of the block minorization and the zero sum
of a nonzero-eigenvalue eigenvector of the centered transition. -/

namespace Overlap

open Finset
open scoped Matrix

/-- The complexified uniform projection on the permutation states. -/
noncomputable def uniformTransition (m : ℕ) : Matrix (Pattern m) (Pattern m) ℂ :=
  fun _ _ => (m.factorial:ℂ)⁻¹

/-- Subtract the uniform projection from the complexified transition matrix. -/
noncomputable def centeredTransition (m : ℕ) : Matrix (Pattern m) (Pattern m) ℂ :=
  (transitionMatrix m).map Complex.ofRealHom - uniformTransition m

private theorem sum_centered_col (m : ℕ) (j : Pattern m) :
    ∑ i, centeredTransition m i j = 0 := by
  simp only [centeredTransition,Matrix.sub_apply,Matrix.map_apply,Complex.ofRealHom_eq_coe,
    uniformTransition,sum_sub_distrib,←Complex.ofReal_sum,transition_col_sum,Complex.ofReal_one,
    sum_const,card_univ,card_patterns,nsmul_eq_mul]
  have hp : (m.factorial:ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  simp [hp]

private theorem block_row_sum (m k : ℕ) (i : Pattern m) :
    ∑ j, ((transitionMatrix m)^k) i j = 1 := by
  classical
  induction k with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    simp only [pow_succ,Matrix.mul_apply]
    rw [sum_comm]
    simpa only [←mul_sum,transition_row_sum_by_rank,mul_one] using ih

/-- Every nonzero centered eigenvalue contracts by at least the common mass
of the `m`-step transition block. -/
theorem centeredTransition_eigenvalue_power_bound {m : ℕ} {z : ℂ}
    (hz : z ∈ spectrum ℂ (centeredTransition m)) (hne : z ≠ 0) :
    ‖z‖^m ≤ 1 - (m.factorial:ℝ)/(m+1:ℕ)^m := by
  classical
  let P := transitionMatrix m
  let A := centeredTransition m
  let u := (m.factorial:ℂ)⁻¹
  let ε := (1/((m:ℝ)+1))^m
  have hs : z ∈ spectrum ℂ A.toLin' := by simpa only [Matrix.spectrum_toLin'] using hz
  obtain ⟨x,hx⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hs).exists_hasEigenvector
  have ev : A *ᵥ x = z • x := hx.apply_eq_smul
  have hev (i : Pattern m) : ∑ j, A i j*x j = z*x i := congrFun ev i
  have hzsum : z*(∑ j, x j)=0 := calc
    _ = ∑ j, z*x j := mul_sum ..
    _ = ∑ i, ∑ j, A i j*x j := sum_congr rfl (fun i _ => (hev i).symm)
    _ = ∑ j, (∑ i, A i j)*x j := by rw [sum_comm]; simp only [sum_mul]
    _ = 0 := by simp only [A,sum_centered_col,zero_mul,sum_const_zero]
  have xsum : ∑ j, x j = 0 := (mul_eq_zero.mp hzsum).resolve_left hne
  have evP : (P.map Complex.ofRealHom) *ᵥ x = z • x := by
    funext i
    change ∑ j, (P i j:ℂ)*x j = z*x i
    rw [←hev i]
    change _ = ∑ j, ((P i j:ℂ)-u)*x j
    simp only [sub_mul,sum_sub_distrib,←mul_sum,xsum,mul_zero,sub_zero]
  have evPow (k : ℕ) : ((P.map Complex.ofRealHom)^k) *ᵥ x = (z^k) • x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,←Matrix.mulVec_mulVec,evP,Matrix.mulVec_smul,ih,smul_smul,pow_succ,mul_comm z]
  have atBlock (i : Pattern m) :
      z^m*x i = ∑ j, (((P^m) i j-ε:ℝ):ℂ)*x j := by
    have e := congrFun (evPow m) i
    rw [←Matrix.map_pow] at e
    change ∑ j, (((P^m) i j:ℝ):ℂ)*x j = z^m*x i at e
    simp only [Complex.ofReal_sub,sub_mul,sum_sub_distrib,←mul_sum,xsum,mul_zero,sub_zero]
    exact e.symm
  obtain ⟨i,_,high⟩ := exists_max_image (univ : Finset (Pattern m)) (fun j => ‖x j‖) univ_nonempty
  have hip : 0 < ‖x i‖ := by
    by_contra! h
    apply hx.2
    funext j
    apply norm_eq_zero.mp
    exact le_antisymm ((high j (mem_univ j)).trans h) (norm_nonneg _)
  have residual (j : Pattern m) : 0 ≤ (P^m) i j-ε := sub_nonneg.mpr (transition_pow_m_lower i j)
  have scaled : ‖z‖^m*‖x i‖ ≤ (1-(m.factorial:ℝ)*ε)*‖x i‖ := calc
    _ = ‖z^m*x i‖ := by rw [norm_mul,norm_pow]
    _ = ‖∑ j, (((P^m) i j-ε:ℝ):ℂ)*x j‖ := by rw [atBlock]
    _ ≤ ∑ j, ‖(((P^m) i j-ε:ℝ):ℂ)*x j‖ := norm_sum_le _ _
    _ ≤ ∑ j, ((P^m) i j-ε)*‖x i‖ := by
      apply sum_le_sum
      intro j _
      rw [norm_mul,Complex.norm_of_nonneg (residual j)]
      exact mul_le_mul_of_nonneg_left (high j (mem_univ j)) (residual j)
    _ = _ := by
      rw [←sum_mul,sum_sub_distrib,block_row_sum]
      simp [card_patterns]
  have h := (mul_le_mul_iff_left₀ hip).mp scaled
  simpa [ε,div_eq_mul_inv] using h

/-- The full complex spectrum of the centered transition lies strictly
inside the open unit disk. -/
theorem centeredTransition_spectrum_norm_lt_one {m : ℕ} {z : ℂ}
    (hz : z ∈ spectrum ℂ (centeredTransition m)) : ‖z‖ < 1 := by
  by_cases h : z=0
  · simp [h]
  have hb := centeredTransition_eigenvalue_power_bound hz h
  have hp : 0 < (m.factorial:ℝ)/(m+1:ℕ)^m := by positivity
  by_contra! hn
  have := one_le_pow₀ hn (n := m)
  linarith

theorem centeredTransition_charpoly_roots_norm_lt_one {m : ℕ} {z : ℂ}
    (hz : (centeredTransition m).charpoly.IsRoot z) : ‖z‖ < 1 :=
  centeredTransition_spectrum_norm_lt_one (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz)

end Overlap
