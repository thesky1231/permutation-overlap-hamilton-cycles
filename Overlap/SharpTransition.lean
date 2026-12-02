import Overlap.Spread
import Overlap.ReturnsGraph

namespace Overlap

private def outgoingFiberEquiv {m : ℕ} (p : Pattern m) :
    (Σ q : Pattern m, {a : Pattern (m+1) // prefixPattern a = p ∧ suffixPattern a = q}) ≃
      {a : Pattern (m+1) // prefixPattern a = p} where
  toFun x := ⟨x.2.val, x.2.property.1⟩
  invFun x := ⟨suffixPattern x.val, ⟨x.val,x.property,rfl⟩⟩
  left_inv := by
    rintro ⟨q,⟨a,hp,hq⟩⟩
    subst q
    rfl
  right_inv := by rintro ⟨a,ha⟩; rfl

theorem sum_arcMultiplicity_row {m : ℕ} (p : Pattern m) :
    ∑ q, arcMultiplicity p q = m+1 := by
  classical
  simp only [arcMultiplicity,Nat.card_eq_fintype_card,←Fintype.card_sigma]
  rw [Fintype.card_congr (outgoingFiberEquiv p), ←Nat.card_eq_fintype_card]
  exact degree (Fin.last m) p

theorem transition_row_sum {m : ℕ} (p : Pattern m) :
    ∑ q, transitionMatrix m p q = 1 := by
  classical
  simp only [transitionMatrix,←Finset.sum_div,←Nat.cast_sum,sum_arcMultiplicity_row,Nat.cast_add,Nat.cast_one]
  exact div_self (by positivity)

theorem transition_pow_row_sum {m : ℕ} (k : ℕ) (p : Pattern m) :
    ∑ q, (transitionMatrix m ^ k) p q = 1 := by
  classical
  induction k with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    simp only [pow_succ,Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [←Finset.mul_sum,transition_row_sum,mul_one,ih]

theorem transition_pow_le_one {m : ℕ} (k : ℕ) (p q : Pattern m) :
    (transitionMatrix m ^ k) p q ≤ 1 := by
  classical
  rw [←transition_pow_row_sum k p]
  exact Finset.single_le_sum (fun x _ => transition_pow_nonneg k p x) (Finset.mem_univ q)

theorem transition_arc_support {m : ℕ} (p q : Pattern m)
    (h : transitionMatrix m p q ≠ 0) :
    ∃ a : Pattern (m+1), prefixPattern a = p ∧ suffixPattern a = q := by
  classical
  by_contra hn
  have hempty : IsEmpty {a : Pattern (m+1) // prefixPattern a = p ∧ suffixPattern a = q} :=
    ⟨fun a => hn ⟨a.val,a.property⟩⟩
  apply h
  simp [transitionMatrix,arcMultiplicity,Nat.card_eq_fintype_card]

/-- The actual permutation-overlap transition matrix satisfies the sharp
normalized return bound at every positive time no greater than m/3. -/
theorem transition_short_return_trace {m k : ℕ} (hk : 0 < k) (hkm : 3*k ≤ m) :
    Matrix.trace (transitionMatrix m ^ k) / (m.factorial:ℝ) ≤ (3:ℝ)^(-(m:ℝ)/3) :=
  matrix_pow_short_return_trace hk hkm (transitionMatrix m) transition_arc_support
    (fun p => ⟨transition_pow_nonneg k p p, transition_pow_le_one k p p⟩)

end Overlap

#print axioms Overlap.transition_short_return_trace
