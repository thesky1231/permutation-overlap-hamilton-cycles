import Overlap.Mixing
import Overlap.SharpTransition
import Overlap.Tail

namespace Overlap
open Finset Filter Asymptotics

noncomputable def returnTrace (m k : ℕ) : ℝ := Matrix.trace (transitionMatrix m ^ k)

theorem returnTrace_nonneg (m k : ℕ) : 0 ≤ returnTrace m k :=
  Finset.sum_nonneg (fun p _ => transition_pow_nonneg k p p)

theorem medium_trace (m k : ℕ) (h : m/3 ≤ k) :
    returnTrace m k / (m.factorial:ℝ) ≤ ((m/3+1).factorial:ℝ)/(m+1:ℕ)^(m/3) := by
  let b : ℝ := ((m/3+1).factorial:ℝ)/(m+1:ℕ)^(m/3)
  have he (p q : Pattern m) : (transitionMatrix m ^ (m/3)) p q ≤ b := by
    simpa [b] using transition_pow_le_factorial (m/3) (Nat.div_le_self m 3) p q
  have hf (p : Pattern m) : (transitionMatrix m^k) p p ≤ b := by
    simpa [Nat.add_sub_of_le h] using transition_pow_bound_later he (k-m/3) p p
  apply (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos m)).mpr
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => hf p)
  simpa [returnTrace,Matrix.trace,b,card_patterns,mul_comm] using hsum

/-- The complete small, intermediate and large time estimates for this graph,
combined into a numerical bound on the convergent signed return series. -/
theorem return_series_error (m : ℕ) (hm : 3 ≤ m) :
    Summable (fun k:ℕ => ((returnTrace m k-1)/(m.factorial:ℝ))/(k:ℝ)) ∧
    |∑' k:ℕ, ((returnTrace m k-1)/(m.factorial:ℝ))/(k:ℝ)| ≤
      768*(3:ℝ)^(-(m:ℝ)/3)*Real.log (m+1:ℕ) :=
  Tail.explicit_normalized_error m hm _ (returnTrace_nonneg m)
    (fun _ hk hK => transition_short_return_trace hk (by omega))
    (fun k h => medium_trace m k h.le) (transition_trace_geometric m)

/-- Big-O for the normalized trace correction in the directed tree count. -/
theorem return_series_isBigO :
    (fun m : ℕ => ∑' k : ℕ, ((returnTrace m k-1)/(m.factorial : ℝ))/(k : ℝ)) =O[atTop]
      (fun m : ℕ => (3 : ℝ)^(-(m : ℝ)/3)*Real.log (m+1 : ℕ)) :=
  Tail.normalized_error_isBigO returnTrace (fun m _ => returnTrace_nonneg m)
    (fun _ _ _ hk hK => transition_short_return_trace hk (by omega))
    (fun m _ k h => medium_trace m k h.le) (fun m _ => transition_trace_geometric m)

end Overlap
#print axioms Overlap.return_series_isBigO
