import Overlap.SpreadUpper

/-! A finite-state Doeblin bound for the overlap transition matrix. In each
block the common mass has size `M * ε`, where `M` is the number of states and
`ε` is the uniform lower bound for the entries of the block transition. -/

namespace Overlap
namespace Mixing

open Finset

private theorem power_row {α : Type*} [Fintype α] [DecidableEq α]
    (P : Matrix α α ℝ) (h : ∀ i, ∑ j, P i j = 1) (k : ℕ) (i : α) :
    ∑ j, (P^k) i j = 1 := by
  classical
  induction k with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    simp only [pow_succ,Matrix.mul_apply]
    rw [sum_comm]
    simpa only [←mul_sum,h,mul_one] using ih

private theorem power_col {α : Type*} [Fintype α] [DecidableEq α]
    (P : Matrix α α ℝ) (h : ∀ j, ∑ i, P i j = 1) (k : ℕ) (j : α) :
    ∑ i, (P^k) i j = 1 := by
  classical
  induction k with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    simp only [pow_succ',Matrix.mul_apply]
    rw [sum_comm]
    simpa only [←sum_mul,h,one_mul] using ih

/-- Propagate a lower bound on every entry of a probability row through a
column of a doubly stochastic block. -/
private theorem single_block {α : Type*} [Fintype α] (s b : α → ℝ)
    (hs : ∑ i, s i = 1) (hb : ∑ i, b i = 1) (β ε : ℝ)
    (hβ : ∀ i, β ≤ s i) (hε : ∀ i, ε ≤ b i) :
    β + (1-(Fintype.card α : ℝ)*β)*ε ≤ ∑ i, s i*b i := by
  have hw : ∑ i, (s i-β) = 1-(Fintype.card α : ℝ)*β := by
    rw [sum_sub_distrib,hs]; simp
  calc
    _ = β*(∑ i, b i) + ∑ i, (s i-β)*ε := by rw [←sum_mul,hb,hw]; ring
    _ ≤ β*(∑ i, b i) + ∑ i, (s i-β)*b i :=
      add_le_add_right (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hε i) (sub_nonneg.mpr (hβ i))) _
    _ = _ := by rw [mul_sum,←sum_add_distrib]; apply sum_congr rfl; intros; ring

/-- Exponential trace bound for a finite doubly stochastic chain with a
uniform lower bound on each entry of its `m`-step transition matrix. -/
theorem doeblin_trace {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (P : Matrix α α ℝ) (m : ℕ) (ε : ℝ)
    (nonneg : ∀ k i j, 0 ≤ (P^k) i j)
    (row : ∀ i, ∑ j, P i j = 1) (col : ∀ j, ∑ i, P i j = 1)
    (minor : ∀ i j, ε ≤ (P^m) i j) (k : ℕ) :
    |(P^k).trace-1| ≤ (Fintype.card α:ℝ) *
      Real.exp (-((Fintype.card α:ℝ)*ε)*(k/m:ℕ)) := by
  classical
  let M : ℝ := Fintype.card α
  let r := 1-M*ε
  have hM : 1 ≤ M := by
    change (1:ℝ) ≤ (Fintype.card α:ℝ)
    exact_mod_cast (show 1 ≤ Fintype.card α from Fintype.card_pos)
  have hMp : 0 < M := by linarith
  have hr : 0 ≤ r := by
    let i : α := Classical.choice inferInstance
    have h := sum_le_sum (s := (univ : Finset α)) fun (j : α) _ => minor i j
    simp only [sum_const,card_univ,nsmul_eq_mul,power_row P row] at h
    exact sub_nonneg.mpr h
  have lower (s ℓ : ℕ) (i j : α) :
      (1-r^ℓ)/M ≤ (P^(s+m*ℓ)) i j := by
    induction ℓ generalizing i j with
    | zero => simpa using nonneg s i j
    | succ ℓ ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,pow_add P,Matrix.mul_apply]
      have h := single_block (fun t => (P^(s+m*ℓ)) i t) (fun t => (P^m) t j)
        (power_row P row _ i) (power_col P col _ j) ((1-r^ℓ)/M) ε
        (fun t => ih i t) (fun t => minor t j)
      apply le_trans _ h
      have hr' : r=1-M*ε := rfl
      rw [pow_succ]
      field_simp [hMp.ne']
      nlinarith [congrArg (fun x : ℝ => r^ℓ*x) hr']
  let w := r^(k/m)
  let β := (1-w)/M
  have hw : 0 ≤ w := pow_nonneg hr _
  have hβ : M*β=1-w := by dsimp [β]; field_simp
  have low (i j : α) : β ≤ (P^k) i j := by
    simpa only [Nat.mod_add_div,β,w] using lower (k%m) (k/m) i j
  have upper (i : α) : (P^k) i i - β ≤ w := by
    calc
      _ ≤ ∑ j, ((P^k) i j - β) :=
        single_le_sum (fun j _ => sub_nonneg.mpr (low i j)) (mem_univ i)
      _ = w := by rw [sum_sub_distrib,power_row P row]; simp only [sum_const,card_univ,nsmul_eq_mul]; linarith
  have lo : M*β ≤ (P^k).trace := by
    have h := sum_le_sum (s := (univ : Finset α)) fun i _ => low i i
    simpa [Matrix.trace,M,mul_add] using h
  have hi : (P^k).trace ≤ M*(w+β) := by
    have h := sum_le_sum (s := (univ : Finset α)) fun i _ => (sub_le_iff_le_add.mp (upper i))
    simpa [Matrix.trace,M,mul_add] using h
  have habs : |(P^k).trace-1| ≤ M*w := by
    have hwM := mul_le_mul_of_nonneg_right hM hw
    apply abs_le.mpr
    constructor <;> nlinarith
  refine habs.trans (mul_le_mul_of_nonneg_left ?_ hMp.le)
  have rexp : r ≤ Real.exp (-(M*ε)) := by
    have h := Real.add_one_le_exp (-(M*ε))
    dsimp [r]
    linarith
  have h := pow_le_pow_left₀ hr rexp (k/m)
  simpa only [w,←Real.exp_nat_mul,mul_comm (↑(k/m) : ℝ)] using h

end Mixing

/-- Long return estimate for the actual overlap chain, at every time. -/
theorem transition_trace_geometric (m k : ℕ) :
    |((transitionMatrix m)^k).trace-1| ≤ (m.factorial : ℝ) *
      Real.exp (-((m.factorial:ℝ)/(m+1:ℕ)^m)*(k/m:ℕ)) := by
  have h := Mixing.doeblin_trace (transitionMatrix m) m ((1/((m:ℝ)+1))^m)
    transition_pow_nonneg transition_row_sum_by_rank transition_col_sum transition_pow_m_lower k
  simpa [card_patterns,one_div,div_eq_mul_inv] using h

end Overlap
