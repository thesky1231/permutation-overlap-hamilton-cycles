import Overlap.Correction
import Overlap.Best
import Overlap.SpectralGap
import Overlap.SpectralTrace
import Overlap.TreeSpectral
import Overlap.RootLimit

open Filter Asymptotics
namespace Overlap

private theorem count_log_algebra {H M n T : ℕ} (hm : 0<M) (hn : 0<n) (ht : 0<T)
    (hH : H=T*M^M) :
    Real.log (H:ℝ)-((M:ℝ)-1)*Real.log ((n*M:ℕ):ℝ) =
      Real.log ((M:ℝ)*T/(n:ℝ)^(M-1)) := by
  have m0 : (M:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have n0 : (n:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have t0 : (T:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt ht)
  rw [hH]; push_cast
  rw [Real.log_mul t0 (pow_ne_zero _ m0),Real.log_pow,Real.log_mul n0 m0,
    Real.log_div (mul_ne_zero m0 t0) (pow_ne_zero _ n0),Real.log_mul m0 t0,Real.log_pow,
    Nat.cast_sub hm]
  push_cast
  ring

private theorem det_pos {m : ℕ} : 0 < ‖(1-centeredTransition m).det‖ := by
  apply norm_pos_iff.mpr
  have e := Spectral.det_aeval (centeredTransition m) (1-Polynomial.X)
  simp only [map_sub,map_one,Polynomial.aeval_X,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X] at e
  rw [e]
  intro hz
  obtain ⟨z,hz,he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
  have small := centeredTransition_charpoly_roots_norm_lt_one (Polynomial.isRoot_of_mem_roots hz)
  rw [←sub_eq_zero.mp he] at small
  simp at small

private theorem return_log (m : ℕ)
    (hp : ∀ k : ℕ, 0<k → ((centeredTransition m)^k).trace = ((returnTrace m k:ℝ):ℂ)-1) :
    (∑' k:ℕ, ((returnTrace m k-1)/(m.factorial:ℝ))/(k:ℝ)) =
      -Real.log ‖(1-centeredTransition m).det‖/(m.factorial:ℝ) := by
  have hs := Spectral.log_det_trace (centeredTransition m)
    (fun z hz => centeredTransition_charpoly_roots_norm_lt_one (Polynomial.isRoot_of_mem_roots hz))
  have h := (hs.div_const (m.factorial:ℝ)).tsum_eq
  rw [←h]
  apply tsum_congr
  intro k
  rcases k with _ | k
  · simp
  · rw [hp _ (by omega)]
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.one_re]
    ring

private theorem combine_estimates (m : ℕ) (hm : 3 ≤ m) (a : Pattern (m+1))
    (hd : ‖(1-centeredTransition m).det‖ =
      (m.factorial:ℝ)*(treeCount (prefixPattern a):ℝ)/((m+1:ℕ):ℝ)^(m.factorial-1))
    (hp : ∀ k : ℕ, 0<k → ((centeredTransition m)^k).trace = ((returnTrace m k:ℝ):ℂ)-1) :
    |Real.log (HamiltonianCount m : ℝ) - ((m.factorial:ℝ)-1)*Real.log ((m+1).factorial:ℝ)| ≤
      768*((m.factorial:ℝ)*(3:ℝ)^(-(m:ℝ)/3)*Real.log (m+1)) := by
  have M := Nat.factorial_pos m
  have tp : 0<treeCount (prefixPattern a) := by
    by_contra! ht
    have e : treeCount (prefixPattern a)=0 := by omega
    have h := det_pos (m:=m)
    rw [hd,e] at h; simp at h
  have iden := count_log_algebra M (Nat.succ_pos m) tp (Best.best_tree_count a)
  rw [←Nat.factorial_succ,←hd] at iden
  rw [iden]
  have h := (return_series_error m hm).2
  have rm : (0:ℝ) < m.factorial := by exact_mod_cast M
  rw [return_log m hp,abs_div,abs_neg,abs_of_pos rm] at h
  have bound := (div_le_iff₀ rm).mp h
  apply le_trans bound (le_of_eq ?_)
  push_cast
  ring

/-- Complete finite error estimate for the number of directed Hamiltonian cycles,
with cycles counted up to rotation and m one less than the permutation length. -/
theorem finite_log_estimate (m : ℕ) (hm : 3 ≤ m) :
    |Real.log (HamiltonianCount m : ℝ) - ((m.factorial:ℝ)-1)*Real.log ((m+1).factorial:ℝ)| ≤
      768*((m.factorial:ℝ)*(3:ℝ)^(-(m:ℝ)/3)*Real.log (m+1)) := by
  let a : Pattern (m+1) := Equiv.refl _
  exact combine_estimates m hm a (norm_det_one_sub_centeredTransition (prefixPattern a))
    (fun k hk => centeredTransition_pow_trace m k hk)

/-- The logarithmic asymptotic for Feldman's graph. -/
theorem log_estimate : LogEstimate := by
  apply Asymptotics.IsBigO.of_bound 768
  filter_upwards [eventually_ge_atTop 3] with m hm
  have h := finite_log_estimate m hm
  have hn : 0 ≤ (m.factorial:ℝ)*(3:ℝ)^(-(m:ℝ)/3)*Real.log (m+1) :=
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by norm_num) _))
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) m]))
  simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using h

/-- The per-vertex growth rate, with the count taken in the original graph. -/
theorem hamiltonian_root_limit :
    Filter.Tendsto (fun m : ℕ => (HamiltonianCount m:ℝ)^((1:ℝ)/(m.factorial:ℝ)) /
      ((m+1).factorial:ℝ)) Filter.atTop (nhds 1) :=
  root_limit log_estimate

end Overlap
#print axioms Overlap.finite_log_estimate
#print axioms Overlap.log_estimate
#print axioms Overlap.hamiltonian_root_limit
