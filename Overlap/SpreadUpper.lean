import Overlap.Spread

namespace Overlap
open Finset

/-- Append a label of rank r and forget the first position. -/
def nextPattern {m : ℕ} (p : Pattern m) (r : Fin (m+1)) : Pattern m :=
  suffixPattern (insertPos (Fin.last m) r p)

/-- Prepend a label of rank r and forget the last position. -/
def previousPattern {m : ℕ} (q : Pattern m) (r : Fin (m+1)) : Pattern m :=
  prefixPattern (insertPos 0 r q)

private theorem joint_fiber_card {m : ℕ} (d : Fin (m+1))
    (other : Pattern (m+1) → Pattern m) (p q : Pattern m) :
    Nat.card {a : Pattern (m+1) // erasePos d a = p ∧ other a = q} =
    Nat.card {r : Fin (m+1) // other (insertPos d r p) = q} := by
  have restore (a : Pattern (m+1)) (h : erasePos d a = p) : insertPos d (a d) p = a := by
    rw [←h,insert_erase]
  apply Nat.card_congr
  exact {
    toFun := fun a => ⟨a.val d,(congrArg other (restore a.val a.property.1)).trans a.property.2⟩
    invFun := fun r => ⟨insertPos d r.val p,erase_insert ..,r.property⟩
    left_inv := by
      intro a
      apply Subtype.ext
      change insertPos d (a.val d) p = a.val
      exact restore a.val a.property.1
    right_inv := by intro r; apply Subtype.ext; exact insert_at .. }

theorem arcMultiplicity_out {m : ℕ} (p q : Pattern m) :
    arcMultiplicity p q = Nat.card {r : Fin (m+1) // nextPattern p r = q} :=
  joint_fiber_card (Fin.last m) suffixPattern p q

theorem arcMultiplicity_in {m : ℕ} (p q : Pattern m) :
    arcMultiplicity p q = Nat.card {r : Fin (m+1) // previousPattern q r = p} := by
  calc
    arcMultiplicity p q =
        Nat.card {a : Pattern (m+1) // erasePos 0 a = q ∧ prefixPattern a = p} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _ => and_comm)
    _ = _ := joint_fiber_card 0 prefixPattern q p

private theorem sum_card_fibers {α β : Type*} [Fintype α] [Fintype β] (f : α → β)
    (h : β → ℝ) :
    ∑ q : β, (Nat.card {a : α // f a = q} : ℝ) * h q = ∑ r : α, h (f r) := by
  classical
  rw [←Fintype.sum_fiberwise f (fun r => h (f r))]
  apply sum_congr rfl
  intro q _
  calc
    _ = ∑ _ : {a : α // f a = q}, h q := by simp [Nat.card_eq_fintype_card]
    _ = _ := by
      apply sum_congr rfl
      intro a _
      rw [a.property]

theorem transition_sum_out {m : ℕ} (p : Pattern m) (f : Pattern m → ℝ) :
    ∑ q, transitionMatrix m p q * f q = (∑ r, f (nextPattern p r)) / ((m : ℝ)+1) := by
  simp only [transitionMatrix,arcMultiplicity_out,div_mul_eq_mul_div,←sum_div]
  rw [sum_card_fibers]

theorem transition_sum_in {m : ℕ} (q : Pattern m) (f : Pattern m → ℝ) :
    ∑ p, transitionMatrix m p q * f p = (∑ r, f (previousPattern q r)) / ((m : ℝ)+1) := by
  simp only [transitionMatrix,arcMultiplicity_in,div_mul_eq_mul_div,←sum_div]
  rw [sum_card_fibers]

theorem transition_row_sum_by_rank {m : ℕ} (p : Pattern m) : ∑ q, transitionMatrix m p q = 1 := by
  have h := transition_sum_out p (fun _ => 1)
  simpa [show ((m : ℝ)+1) ≠ 0 by positivity] using h

theorem transition_col_sum {m : ℕ} (q : Pattern m) : ∑ p, transitionMatrix m p q = 1 := by
  have h := transition_sum_in q (fun _ => 1)
  simpa [show ((m : ℝ)+1) ≠ 0 by positivity] using h

/-- Relative order on positions still present after k successive shifts. -/
def SurvivorAgreement {m : ℕ} (k : ℕ) (p q : Pattern m) : Prop :=
  ∀ (i j : ℕ) (hi : i+k < m) (hj : j+k < m),
    p ⟨i+k,hi⟩ < p ⟨j+k,hj⟩ ↔ q ⟨i,by omega⟩ < q ⟨j,by omega⟩

private theorem next_old_old {m : ℕ} (p : Pattern m) (r : Fin (m+1))
    (i j : ℕ) (hi : i+1 < m) (hj : j+1 < m) :
    nextPattern p r ⟨i,by omega⟩ < nextPattern p r ⟨j,by omega⟩ ↔
    p ⟨i+1,hi⟩ < p ⟨j+1,hj⟩ := by
  simp only [nextPattern,suffixPattern,erase_lt_iff,Fin.succAbove_zero]
  have he (a : ℕ) (ha : a+1 < m) : (⟨a,by omega⟩ : Fin m).succ =
      (Fin.last m).succAbove ⟨a+1,ha⟩ := by rw [Fin.succAbove_last]; rfl
  rw [he i hi,he j hj,insert_away,insert_away]
  exact r.succAboveOrderEmb.lt_iff_lt

private theorem next_old_new {m : ℕ} (p : Pattern m) (r : Fin (m+1))
    (i : ℕ) (hi : i+1 < m) :
    nextPattern p r ⟨i,by omega⟩ < nextPattern p r ⟨m-1,by omega⟩ ↔
    (p ⟨i+1,hi⟩).val < r.val := by
  simp only [nextPattern,suffixPattern,erase_lt_iff,Fin.succAbove_zero]
  have h₁ : (⟨i,by omega⟩ : Fin m).succ =
      (Fin.last m).succAbove ⟨i+1,hi⟩ := by rw [Fin.succAbove_last]; rfl
  have h₂ : (⟨m-1,by omega⟩ : Fin m).succ = Fin.last m := by
    apply Fin.ext
    simp only [Fin.val_succ,Fin.val_last]
    omega
  rw [h₁,h₂,insert_away,insert_at,Fin.succAbove_lt_iff_castSucc_lt]
  rfl

theorem positive_power_survivors {m : ℕ} (k : ℕ) (p q : Pattern m)
    (h : 0 < (transitionMatrix m ^ k) p q) : SurvivorAgreement k p q := by
  classical
  induction k generalizing p with
  | zero =>
    have e : p=q := by by_contra ne; simp [ne] at h
    subst q
    intro i j hi hj
    rfl
  | succ k ih =>
    have hx : 0 < (∑ r, (transitionMatrix m ^ k) (nextPattern p r) q) / ((m : ℝ)+1) := by
      simpa only [pow_succ',Matrix.mul_apply,transition_sum_out] using h
    have hy := (div_pos_iff_of_pos_right (by positivity : 0 < (m : ℝ)+1)).mp hx
    obtain ⟨r,_,hr⟩ := (sum_pos_iff_of_nonneg
      (fun r _ => transition_pow_nonneg k (nextPattern p r) q)).mp hy
    have hs := ih (nextPattern p r) hr
    intro i j hi hj
    exact (next_old_old p r (i+k) (j+k) hi hj).symm.trans (hs i j (by omega) (by omega))

/-- The endpoint fixes the relative rank of the latest insertion among all old labels
that will survive the remaining shifts. -/
private theorem rank_signature {m k : ℕ} (hk : k < m) (p q : Pattern m) (r : Fin (m+1))
    (hr : 0 < (transitionMatrix m ^ k) (nextPattern p r) q) (i : Fin m) (hi : k+1 ≤ i.val) :
    (p i).val < r.val ↔
      q ⟨i.val-1-k,by have := i.isLt; omega⟩ < q ⟨m-1-k,by omega⟩ := by
  have hs := positive_power_survivors k (nextPattern p r) q hr
    (i.val-1-k) (m-1-k) (by have := i.isLt; omega) (by omega)
  have h₁ : i.val-1-k+k = i.val-1 := by omega
  have h₂ : m-1-k+k = m-1 := by omega
  simp only [h₁,h₂] at hs
  have hold := next_old_new p r (i.val-1) (by have := i.isLt; omega)
  have he : (⟨i.val-1+1,by have := i.isLt; omega⟩ : Fin m) = i := by
    apply Fin.ext; change i.val-1+1 = i.val; omega
  simpa only [he] using hold.symm.trans hs

private theorem cut_set_card {m : ℕ} (p : Pattern m) (r : Fin (m+1)) :
    (univ.filter (fun i : Fin m => (p i).val < r.val)).card = r.val := by
  classical
  rw [card_filter]
  calc
    _ = ∑ i : Fin m, if i.val < r.val then 1 else 0 :=
      Equiv.sum_comp p (fun i => if i.val < r.val then (1:ℕ) else 0)
    _ = _ := by
      rw [←card_filter (fun i : Fin m => i.val < r.val)]
      exact Fin.card_filter_val_lt.trans (Nat.min_eq_right (by have := r.isLt; omega))

/-- Cuts giving the same comparisons on all but j ranks are distinguished by how
many of those j omitted ranks lie below the cut. -/
private theorem cuts_card_le {m j : ℕ} (hj : j ≤ m) (p : Pattern m)
    (s : Finset (Fin (m+1)))
    (hs : ∀ r ∈ s, ∀ t ∈ s, ∀ i : Fin m, j ≤ i.val → ((p i).val < r.val ↔ (p i).val < t.val)) :
    s.card ≤ j+1 := by
  classical
  let lower (r : Fin (m+1)) := univ.filter fun i : Fin m => (p i).val < r.val
  let gone (r : Fin (m+1)) := (lower r).filter fun i => i.val < j
  let kept (r : Fin (m+1)) := (lower r).filter fun i => ¬i.val < j
  have balance (r : Fin (m+1)) : (gone r).card + (kept r).card = r.val :=
    (card_filter_add_card_filter_not (s:=lower r) (fun i => i.val < j)).trans (cut_set_card p r)
  have hmax (r : Fin (m+1)) : (gone r).card ≤ j := by
    calc
      _ ≤ (univ.filter (fun i : Fin m => i.val < j)).card := by
        apply card_le_card
        intro a ha
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
      _ = _ := Fin.card_filter_val_lt.trans (Nat.min_eq_right hj)
  have hle : s.card ≤ (range (j+1)).card := by
    apply card_le_card_of_injOn (fun r => (gone r).card)
    · intro r _
      exact mem_range.mpr (Nat.lt_succ_of_le (hmax r))
    · intro r hr t ht hcount
      change (gone r).card = (gone t).card at hcount
      have hk : kept r = kept t := by
        ext i
        simp only [kept,lower,mem_filter,mem_univ,true_and]
        by_cases hi : i.val < j
        · simp [hi]
        · simp only [hi,not_false_eq_true,and_true]
          exact hs r hr t ht i (by omega)
      have hsize := congrArg Finset.card hk
      have hr' := balance r
      have ht' := balance t
      apply Fin.ext
      omega
  simpa using hle

private theorem admissible_ranks_card {m k : ℕ} (hk : k < m) (p q : Pattern m) :
    (univ.filter (fun r : Fin (m+1) => 0 < (transitionMatrix m ^ k) (nextPattern p r) q)).card
      ≤ k+2 := by
  classical
  apply cuts_card_le (j:=k+1) (by omega) p
  intro r hr t ht i hi
  exact (rank_signature hk p q r (mem_filter.mp hr).2 i hi).trans
    (rank_signature hk p q t (mem_filter.mp ht).2 i hi).symm

/-- At most (k+1)! rank histories can join prescribed endpoints in k ≤ m steps. -/
theorem transition_pow_le_factorial {m : ℕ} (k : ℕ) (hk : k ≤ m) (p q : Pattern m) :
    (transitionMatrix m ^ k) p q ≤ ((k+1).factorial : ℝ) / ((m : ℝ)+1)^k := by
  classical
  induction k generalizing p with
  | zero =>
    by_cases hp : p=q <;> simp [hp]
  | succ k ih =>
    let f (r : Fin (m+1)) := (transitionMatrix m ^ k) (nextPattern p r) q
    let s := univ.filter fun r : Fin (m+1) => 0 < f r
    let b : ℝ := ((k+1).factorial : ℝ) / ((m : ℝ)+1)^k
    have hn (r : Fin (m+1)) : 0 ≤ f r := transition_pow_nonneg k _ _
    have hs : s.card ≤ k+2 := admissible_ranks_card (by omega : k < m) p q
    have hsum : ∑ r, f r = ∑ r ∈ s, f r := by
      rw [show s = univ.filter (fun r => 0 < f r) from rfl,sum_filter]
      apply sum_congr rfl
      intro r _
      by_cases hp : 0 < f r
      · simp [hp]
      · have hz : f r = 0 := le_antisymm (le_of_not_gt hp) (hn r)
        simp [hz]
    have hsmall : ∑ r, f r ≤ ((k+2 : ℕ) : ℝ)*b := by
      calc
        _ = ∑ r ∈ s, f r := hsum
        _ ≤ ∑ _ ∈ s, b := sum_le_sum fun r _ => ih (by omega) (nextPattern p r)
        _ = (s.card : ℝ)*b := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by dsimp [b]; positivity)
    calc
      _ = (∑ r, f r)/((m : ℝ)+1) := by
        rw [pow_succ',Matrix.mul_apply,transition_sum_out]
      _ ≤ (((k+2 : ℕ) : ℝ)*b)/((m : ℝ)+1) :=
        div_le_div_of_nonneg_right hsmall (by positivity)
      _ = _ := by
        dsimp [b]
        rw [Nat.factorial_succ (k+1),Nat.cast_mul,pow_succ]
        field_simp

/-- A uniform bound on all entries of one power persists in all subsequent powers,
since each subsequent row is a convex combination with row sum one. -/
theorem transition_pow_bound_later {m K : ℕ} {b : ℝ}
    (h : ∀ p q : Pattern m, (transitionMatrix m ^ K) p q ≤ b)
    (t : ℕ) (p q : Pattern m) : (transitionMatrix m ^ (K+t)) p q ≤ b := by
  classical
  induction t generalizing p with
  | zero => simpa using h p q
  | succ t ih =>
    rw [Nat.add_succ,pow_succ',Matrix.mul_apply]
    calc
      _ ≤ ∑ u : Pattern m, transitionMatrix m p u * b :=
        sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (ih u) (transition_nonneg p u)
      _ = b := by rw [←sum_mul,transition_row_sum_by_rank,one_mul]

end Overlap
