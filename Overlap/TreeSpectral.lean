import Overlap.SpectralGap
import Overlap.Cofactor

/-! The centered transition separates the stationary eigenvalue from the
Laplacian cofactor in the directed matrix-tree theorem. -/

namespace Overlap
open Finset
open scoped Matrix

private theorem complexTransition_row (m : ℕ) (i : Pattern m) :
    ∑ j, (transitionMatrix m i j:ℂ) = 1 := by
  rw [←Complex.ofReal_sum,transition_row_sum_by_rank,Complex.ofReal_one]

private theorem complexTransition_col (m : ℕ) (j : Pattern m) :
    ∑ i, (transitionMatrix m i j:ℂ) = 1 := by
  rw [←Complex.ofReal_sum,transition_col_sum,Complex.ofReal_one]

private theorem complexTransition_uniform (m : ℕ) :
    (transitionMatrix m).map Complex.ofRealHom * uniformTransition m = uniformTransition m := by
  ext i j
  simp [Matrix.mul_apply,uniformTransition,←sum_mul,complexTransition_row]

private theorem uniform_complexTransition (m : ℕ) :
    uniformTransition m * (transitionMatrix m).map Complex.ofRealHom = uniformTransition m := by
  ext i j
  simp [Matrix.mul_apply,uniformTransition,←mul_sum,complexTransition_col]

private theorem uniform_mul_self (m : ℕ) :
    uniformTransition m * uniformTransition m = uniformTransition m := by
  ext i j
  simp only [Matrix.mul_apply,uniformTransition,sum_const,card_univ,card_patterns,nsmul_eq_mul]
  have h : (m.factorial:ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  field_simp

private theorem trans_pow_uniform (m k : ℕ) :
    ((transitionMatrix m).map Complex.ofRealHom)^k * uniformTransition m = uniformTransition m := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,mul_assoc,complexTransition_uniform,ih]

/-- All positive centered powers subtract the same stationary projection. -/
theorem centeredTransition_pow (m k : ℕ) (hk : 0<k) :
    (centeredTransition m)^k = ((transitionMatrix m)^k).map Complex.ofRealHom - uniformTransition m := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  clear hk
  rw [Matrix.map_pow]
  induction t with
  | zero => simp [centeredTransition]
  | succ t ih =>
    rw [pow_succ (centeredTransition m),ih,centeredTransition,sub_mul,mul_sub,mul_sub,
      trans_pow_uniform,uniform_complexTransition,uniform_mul_self,sub_self,sub_zero,
      ←pow_succ]

/-- The centered power trace removes the stationary eigenvalue exactly once. -/
theorem centeredTransition_pow_trace (m k : ℕ) (hk : 0<k) :
    ((centeredTransition m)^k).trace = (((transitionMatrix m)^k).trace:ℂ)-1 := by
  rw [centeredTransition_pow m k hk,Matrix.trace_sub]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.map_apply,Complex.ofRealHom_eq_coe,
    ←Complex.ofReal_sum,uniformTransition,sum_const,card_univ,card_patterns,nsmul_eq_mul]
  have h : (m.factorial:ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  simp [h]


/-- For a matrix with vanishing row and column sums, a uniform update
with row sum one has determinant equal to the state count times any
principal cofactor. The argument uses only determinant-preserving row
and column additions, so it applies to directed graphs as well. -/
private theorem det_uniform_add {V : Type*} [Fintype V] [DecidableEq V]
    (L : Matrix V V ℂ) (r : V) (u : ℂ) (hu : (Fintype.card V:ℂ)*u=1)
    (hr : ∀ i, ∑ j, L i j=0) (hc : ∀ j, ∑ i, L i j=0) :
    Matrix.det (n := V) (fun i j => L i j+u) = (Fintype.card V:ℂ)*
      (L.submatrix (fun x : {i : V // i≠r} => x.val) (fun x : {i : V // i≠r} => x.val)).det := by
  classical
  let A : Matrix V V ℂ := fun i j => L i j+u
  let D (s : Finset V) : Matrix V V ℂ :=
    fun i j => if j=r then 1 else if j∈s then L i j else A i j
  have asum (i : V) : ∑ j, A i j=1 := by
    change ∑ j, (L i j+u)=1
    simp [sum_add_distrib,hr,hu]
  have hD (s : Finset V) : (D s).det=A.det := by
    induction s using Finset.induction_on with
    | empty =>
      have h : D ∅ = A.updateCol r (fun _ => 1) := by
        ext i j
        by_cases e : j=r
        · subst j; rw [Matrix.updateCol_self]; simp [D]
        · rw [Matrix.updateCol_ne e]; simp [D,e]
      rw [h]
      simpa only [one_smul,asum] using Matrix.det_updateCol_sum A r (fun _ => (1:ℂ))
    | @insert a s ha ih =>
      by_cases ea : a=r
      · subst a
        have h : D (insert r s)=D s := by
          ext i j; by_cases e : j=r <;> simp [D,e]
        rw [h,ih]
      · have h : D (insert a s)=(D s).updateCol a
            (fun i => (D s) i a+(-u) • (D s) i r) := by
          ext i j
          by_cases e : j=a
          · subst j
            rw [Matrix.updateCol_self]
            simp [D,A,ea,ha]
          · rw [Matrix.updateCol_ne e]
            simp [D,e]
        rw [h,Matrix.det_updateCol_add_smul_self _ ea,ih]
  let E := (D univ).updateRow r (∑ k, (1:ℂ) • D univ k)
  have he : E.det = A.det := by
    dsimp only [E]
    rw [Matrix.det_updateRow_sum,one_smul,hD]
  have root (j : V) : E r j=if j=r then (Fintype.card V:ℂ) else 0 := by
    dsimp only [E]
    rw [Matrix.updateRow_self,Finset.sum_apply]
    by_cases e : j=r <;> simp [D,e,hc]
  have other (i j : {i : V // i≠r}) : E i.val j.val=L i.val j.val := by
    dsimp only [E]
    rw [Matrix.updateRow_ne i.property]
    simp [D,j.property]
  let _ : Subsingleton {i : V // i=r} := ⟨fun i j => Subtype.ext (i.property.trans j.property.symm)⟩
  let _ : Fintype {i : V // i=r} := Subtype.fintype (·=r)
  have singleton : (E.toSquareBlockProp (·=r)).det=Fintype.card V := by
    let i : {i : V // i=r} := ⟨r,rfl⟩
    rw [Matrix.det_eq_elem_of_subsingleton _ i]
    change E r r = _
    simpa using root r
  have minor : E.toSquareBlockProp (fun i => ¬i=r) =
      L.submatrix (fun x : {i : V // i≠r} => x.val) (fun x : {i : V // i≠r} => x.val) := by
    ext i j; exact other i j
  change A.det=_
  rw [←he,Matrix.twoBlockTriangular_det' E (·=r)]
  · exact congrArg₂ (·*·) singleton (congrArg Matrix.det minor)
  intro i hi j hj
  subst i
  simpa [hj] using root j

/-- The determinant of the complex centered transition is the normalized
directed tree count rooted at any prescribed vertex. -/
theorem det_one_sub_centeredTransition {m : ℕ} (r : Pattern m) :
    (1-centeredTransition m).det =
      (m.factorial:ℂ)*(treeCount r:ℂ)/(m+1:ℕ)^(m.factorial-1) := by
  classical
  let L : Matrix (Pattern m) (Pattern m) ℂ :=
    1-(transitionMatrix m).map Complex.ofRealHom
  have hr (i : Pattern m) : ∑ j,L i j=0 := by
    simp [L,Matrix.one_apply,sum_sub_distrib,complexTransition_row]
  have hc (j : Pattern m) : ∑ i,L i j=0 := by
    simp [L,Matrix.one_apply,sum_sub_distrib,complexTransition_col]
  have hM : (m.factorial:ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have hu : (Fintype.card (Pattern m):ℂ)*(m.factorial:ℂ)⁻¹=1 := by
    rw [card_patterns,mul_inv_cancel₀ hM]
  have eq : 1-centeredTransition m = (fun i j => L i j+(m.factorial:ℂ)⁻¹) := by
    ext i j
    simp [centeredTransition,L,uniformTransition]
    ring
  have minor : L.submatrix (fun i : Nonroot r => i.val) (fun i : Nonroot r => i.val) =
      ((m+1:ℕ):ℂ)⁻¹ • (laplacianMinor r).map (Rat.castHom ℂ) := by
    ext i j
    simp only [Matrix.submatrix_apply,L,Matrix.sub_apply,Matrix.one_apply,Matrix.map_apply,
      Complex.ofRealHom_eq_coe,transitionMatrix,Complex.ofReal_div,Complex.ofReal_natCast,
      Complex.ofReal_add,Complex.ofReal_one,Matrix.smul_apply,smul_eq_mul,laplacianMinor,
      map_sub,map_natCast,Nat.cast_add,Nat.cast_one]
    have hp : (m:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
    by_cases e : i=j
    · subst j
      simp [div_eq_mul_inv]
      field_simp
    · have ee : i.val≠j.val := fun h => e (Subtype.ext h)
      simp [e,ee,div_eq_mul_inv]
      ring
  have card : Fintype.card (Nonroot r)=m.factorial-1 := by
    change Fintype.card {i : Pattern m // ¬i=r}=_
    rw [Fintype.card_subtype_compl,card_patterns]
    simp
  have qm : ((laplacianMinor r).map (Rat.castHom ℂ)).det = (treeCount r:ℂ) := calc
    _ = (Rat.castHom ℂ) (laplacianMinor r).det := ((Rat.castHom ℂ).map_det _).symm
    _ = _ := by rw [laplacian_tree_count]; simp
  rw [eq,det_uniform_add L r _ hu hr hc,minor,Matrix.det_smul,qm,card,card_patterns]
  simp [div_eq_mul_inv]
  ring

theorem norm_det_one_sub_centeredTransition {m : ℕ} (r : Pattern m) :
    ‖(1-centeredTransition m).det‖ =
      (m.factorial:ℝ)*(treeCount r:ℝ)/(m+1:ℕ)^(m.factorial-1) := by
  rw [det_one_sub_centeredTransition r,norm_div,norm_mul,norm_pow]
  norm_cast

end Overlap
