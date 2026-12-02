import Overlap.Graph
import Overlap.Returns
import Overlap.ReturnsSharp

namespace Overlap

theorem edge_window_comparison {m : ℕ} (a : Pattern (m+1)) (i j : ℕ)
    (hi : i+1 < m) (hj : j+1 < m) :
    permutationWindow (suffixPattern a) i < permutationWindow (suffixPattern a) j ↔
      permutationWindow (prefixPattern a) (i+1) <
        permutationWindow (prefixPattern a) (j+1) := by
  let x : Fin m := ⟨i, by omega⟩
  let y : Fin m := ⟨j, by omega⟩
  let x' : Fin m := ⟨i+1, hi⟩
  let y' : Fin m := ⟨j+1, hj⟩
  change permutationWindow (suffixPattern a) x.val < permutationWindow (suffixPattern a) y.val ↔
    permutationWindow (prefixPattern a) x'.val < permutationWindow (prefixPattern a) y'.val
  rw [permutationWindow_inside,permutationWindow_inside,permutationWindow_inside,
    permutationWindow_inside]
  change suffixPattern a x < suffixPattern a y ↔ prefixPattern a x' < prefixPattern a y'
  unfold suffixPattern prefixPattern
  rw [erase_lt_iff,erase_lt_iff]
  simp only [Fin.succAbove_zero,Fin.succAbove_last]
  rfl

/-- A closed walk in the overlap multigraph has a comparison-preserving
initial window. Arc labels are retained, including parallel edges. -/
theorem arc_walk_returns {m k : ℕ} (vertices : ℕ → Pattern m)
    (arcs : ℕ → Pattern (m+1))
    (h : ∀ t < k, prefixPattern (arcs t) = vertices t ∧
      suffixPattern (arcs t) = vertices (t+1))
    (hc : vertices k = vertices 0) :
    PreservesComparisons (permutationWindow (vertices 0)) m k := by
  apply closed_walk_preserves (fun t => permutationWindow (vertices t))
  · intro t ht i j hi hj
    obtain ⟨hp,hs⟩ := h t ht
    dsimp
    rw [←hp,←hs]
    exact edge_window_comparison (arcs t) i j hi hj
  · intro i _
    rw [hc]

/-- The same short-return condition for a closed walk built directly from the
line-digraph adjacency in Feldman's question. -/
theorem adjoins_walk_returns {m k : ℕ} (vertices : ℕ → Pattern (m+1))
    (h : ∀ t < k, Adjoins (vertices t) (vertices (t+1)))
    (hc : vertices k = vertices 0) :
    PreservesComparisons (permutationWindow (vertices 0)) (m+1) k := by
  apply closed_walk_preserves (fun t => permutationWindow (vertices t))
  · intro t ht i j hi hj
    let x : Fin m := ⟨i, by omega⟩
    let y : Fin m := ⟨j, by omega⟩
    change permutationWindow (vertices (t+1)) x.castSucc.val <
        permutationWindow (vertices (t+1)) y.castSucc.val ↔
      permutationWindow (vertices t) x.succ.val < permutationWindow (vertices t) y.succ.val
    rw [permutationWindow_inside,permutationWindow_inside,permutationWindow_inside,
      permutationWindow_inside]
    exact ((adjoins_iff ..).mp (h t ht) x y).symm
  · intro i _
    rw [hc]

theorem finite_arc_walk_returns {m k : ℕ} (vertices : Fin (k+1) → Pattern m)
    (arcs : Fin k → Pattern (m+1))
    (h : ∀ t : Fin k, prefixPattern (arcs t) = vertices t.castSucc ∧
      suffixPattern (arcs t) = vertices t.succ)
    (hc : vertices (Fin.last k) = vertices 0) :
    PreservesComparisons (permutationWindow (vertices 0)) m k := by
  let v (t : ℕ) := if ht : t < k+1 then vertices ⟨t,ht⟩ else vertices 0
  let a (t : ℕ) := if ht : t < k then arcs ⟨t,ht⟩ else Equiv.refl (Fin (m+1))
  have hstep (t : ℕ) (ht : t < k) :
      prefixPattern (a t) = v t ∧ suffixPattern (a t) = v (t+1) := by
    simp only [a,v,dif_pos ht,dif_pos (show t < k+1 by omega),dif_pos (show t+1 < k+1 by omega)]
    exact h ⟨t,ht⟩
  have hzero : v 0 = vertices 0 := by simp [v]
  have hlast : v k = vertices (Fin.last k) := by simp [v,Fin.last]
  simpa only [hzero] using arc_walk_returns v a hstep (by rw [hlast,hzero,hc])

/-- A nonzero entry in a matrix power supplies a labelled walk if nonzero
entries of the original matrix are supported on arcs of the overlap graph. -/
theorem walk_of_pow_ne_zero {m : ℕ} (P : Matrix (Pattern m) (Pattern m) ℝ)
    (support : ∀ p q, P p q ≠ 0 → ∃ a : Pattern (m+1),
      prefixPattern a = p ∧ suffixPattern a = q)
    (k : ℕ) (p q : Pattern m) (h : (P^k) p q ≠ 0) :
    ∃ (v : ℕ → Pattern m) (a : ℕ → Pattern (m+1)), v 0 = p ∧ v k = q ∧
      ∀ t < k, prefixPattern (a t) = v t ∧ suffixPattern (a t) = v (t+1) := by
  classical
  induction k generalizing p q with
  | zero =>
    have hpq : p=q := by
      by_contra hn
      simp [pow_zero,hn] at h
    exact ⟨fun _ => p,fun _ => Equiv.refl _,rfl,hpq,by simp⟩
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply] at h
    obtain ⟨r,_,hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hh := mul_ne_zero_iff.mp hr
    obtain ⟨edge,hp,hr⟩ := support p r hh.1
    obtain ⟨v,a,hfirst,hlast,ha⟩ := ih r q hh.2
    let v' : ℕ → Pattern m
      | 0 => p
      | t+1 => v t
    let a' : ℕ → Pattern (m+1)
      | 0 => edge
      | t+1 => a t
    refine ⟨v',a',rfl,hlast,?_⟩
    intro t ht
    cases t with
    | zero => exact ⟨hp,hr.trans hfirst.symm⟩
    | succ t => exact ha t (by omega)

theorem matrix_pow_short_return_trace {m k : ℕ} (hk : 0 < k) (hkm : 3*k ≤ m)
    (P : Matrix (Pattern m) (Pattern m) ℝ)
    (support : ∀ p q, P p q ≠ 0 → ∃ a : Pattern (m+1),
      prefixPattern a = p ∧ suffixPattern a = q)
    (hprob : ∀ p, 0 ≤ (P^k) p p ∧ (P^k) p p ≤ 1) :
    Matrix.trace (P^k) / (m.factorial:ℝ) ≤ (3:ℝ)^(-(m:ℝ)/3) := by
  apply trace_short_returns_sharp hk hkm (P^k) hprob
  intro p hp
  obtain ⟨v,a,hfirst,hlast,ha⟩ := walk_of_pow_ne_zero P support k p p hp
  simpa only [hfirst] using arc_walk_returns v a ha (hlast.trans hfirst.symm)

end Overlap

#print axioms Overlap.arc_walk_returns
#print axioms Overlap.adjoins_walk_returns
#print axioms Overlap.matrix_pow_short_return_trace
