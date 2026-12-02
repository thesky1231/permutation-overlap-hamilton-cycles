import Mathlib

open Polynomial Matrix
namespace Overlap.Spectral

variable {V : Type*} [Fintype V] [DecidableEq V]
private theorem card_roots (A : Matrix V V ℂ) :
    A.charpoly.roots.card = Fintype.card V := by
  rw [(splits_iff_card_roots.mp (IsAlgClosed.splits A.charpoly)),Matrix.charpoly_natDegree_eq_dim]

/-- Polynomial spectral mapping with multiplicities, obtained by factoring the polynomial.
This argument also applies to matrices without an eigenbasis. -/
theorem det_aeval (A : Matrix V V ℂ) (p : ℂ[X]) :
    (aeval A p).det = (A.charpoly.roots.map (fun z => p.eval z)).prod := by
  classical
  let G (q : ℂ[X]) := (aeval A q).det = (A.charpoly.roots.map (fun z => q.eval z)).prod
  have scalar (x : ℂ) : G (C x) := by
    dsimp [G]; simp [Algebra.algebraMap_eq_smul_one,Multiset.map_const',card_roots]
  have mul (u v : ℂ[X]) (hu : G u) (hv : G v) : G (u*v) := by
    dsimp [G] at *; simp [map_mul,Matrix.det_mul,eval_mul,Multiset.prod_map_mul,hu,hv]
  have reversed (x : ℂ) : G (C x-X) := by
    dsimp [G]
    simp only [map_sub,aeval_C,aeval_X,eval_sub,eval_C,eval_X]
    rw [← (IsAlgClosed.splits A.charpoly).eval_eq_prod_roots_of_monic A.charpoly_monic x,Matrix.eval_charpoly]
    rfl
  have factor (x : ℂ) : G (X-C x) := by
    rw [show X-C x = C (-1)*(C x-X) by simp]
    exact mul _ _ (scalar _) (reversed _)
  have many (roots : Multiset ℂ) : G ((roots.map (X-C ·)).prod) := by
    induction roots using Multiset.induction_on with
    | empty => simpa using scalar 1
    | cons a r ih => simpa using mul _ _ (factor a) ih
  change G p
  conv => arg 1; rw [(IsAlgClosed.splits p).eq_prod_roots]
  exact mul _ _ (scalar _) (many _)

theorem power_roots (A : Matrix V V ℂ) (k : ℕ) :
    (A^k).charpoly.roots=A.charpoly.roots.map (fun z => z^k) := by
  let r := A.charpoly.roots.map (fun z => z^k)
  have he : (A^k).charpoly = (r.map (X-C ·)).prod := by
    apply Polynomial.funext; intro t
    have e := det_aeval A (C t-X^k)
    rw [Matrix.eval_charpoly]
    simp only [map_sub,map_pow,aeval_C,aeval_X,eval_sub,eval_C,eval_pow,eval_X] at e
    rw [show algebraMap ℂ (Matrix V V ℂ) t = Matrix.scalar V t from rfl] at e
    simpa [r,Polynomial.eval_multiset_prod,Multiset.map_map,Function.comp_def] using e
  rw [he,Polynomial.roots_multiset_prod_X_sub_C]

theorem trace_powers (A : Matrix V V ℂ) (k : ℕ) :
    (A^k).trace = (A.charpoly.roots.map (fun z => z^k)).sum := by
  rw [Matrix.trace_eq_sum_roots_charpoly,power_roots]

private theorem spectral_sum (l : Multiset ℂ) (h : ∀ z∈l, ‖z‖<1) :
    HasSum (fun k : ℕ => (l.map (fun z => (z^k).re)).sum / (k:ℝ))
      (-Real.log ‖(l.map (fun z => 1-z)).prod‖) := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons z l ih =>
    have hz := h z (by simp)
    have hs := Complex.hasSum_taylorSeries_neg_log hz
    have hne (x : ℂ) (hx : ‖x‖<1) : 1-x≠0 := by
      intro e; rw [←sub_eq_zero.mp e] at hx; simp at hx
    have hp : (l.map (fun x : ℂ => 1-x)).prod≠0 := by
      intro e
      obtain ⟨x,hx,he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp e)
      exact hne x (h x (by simp [hx])) he
    have ht := (Complex.hasSum_re hs).add (ih (fun x hx => h x (by simp [hx])))
    simpa [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr (hne z hz)) (norm_ne_zero_iff.mpr hp),add_div,
      Complex.log_re,Complex.div_natCast_re,neg_add_rev,add_comm] using ht

/-- The logarithmic determinant trace series, using algebraic multiplicities. -/
theorem log_det_trace (A : Matrix V V ℂ) (h : ∀z∈A.charpoly.roots, ‖z‖<1) :
    HasSum (fun k : ℕ => ((A^k).trace).re / (k:ℝ)) (-Real.log ‖(1-A).det‖) := by
  have hp := det_aeval A (1-X)
  simp only [map_sub,map_one,aeval_X,eval_sub,eval_one,eval_X] at hp
  rw [hp]
  have hs := spectral_sum _ h
  convert hs using 1
  funext k
  rw [trace_powers]
  congr 1
  change Complex.reCLM.toLinearMap.toAddMonoidHom _ = _
  rw [AddMonoidHom.map_multiset_sum]
  simp

end Overlap.Spectral
#print axioms Overlap.Spectral.trace_powers
#print axioms Overlap.Spectral.log_det_trace
