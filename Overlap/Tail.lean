import Mathlib

/-! Numerical summation of the three return-probability estimates for the
permutation overlap graph. The return sequence may be signed. -/
namespace Overlap
namespace Tail
open Finset Filter

private theorem geometric_blocks (q : ℝ) (m n : ℕ) (hm : 0 < m) :
    (∑ i ∈ range (m*n), q^(i/m)) = (m:ℝ) * ∑ j ∈ range n, q^j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ,mul_add]
    congr 1
    calc (∑ i ∈ range m, q^((m*n+i)/m)) = ∑ _i ∈ range m, q^n := by
           apply sum_congr rfl; intro i hi
           rw [Nat.mul_add_div hm,Nat.div_eq_of_lt (mem_range.mp hi),add_zero]
         _ = _ := by simp

private theorem finite_block_bound (q : ℝ) (m n : ℕ) (hm : 0 < m) (hq : 0≤q) (hq₁ : q<1) :
    (∑ i ∈ range n, q^(i/m)) ≤ (m:ℝ)/(1-q) := by
  have hn : n ≤ m*n := Nat.le_mul_of_pos_left n hm
  calc _ ≤ ∑ i ∈ range (m*n), q^(i/m) := sum_le_sum_of_subset_of_nonneg
           (fun i hi => mem_range.mpr ((mem_range.mp hi).trans_le hn)) (fun i _ _ => pow_nonneg hq _)
       _ = _ := geometric_blocks q m n hm
       _ ≤ (m:ℝ)*(∑' j:ℕ,q^j) := mul_le_mul_of_nonneg_left
          ((summable_geometric_of_lt_one hq hq₁).sum_le_tsum (range n) (fun i _ => pow_nonneg hq _)) (by positivity)
       _ = _ := by rw [tsum_geometric_of_lt_one hq hq₁,div_eq_mul_inv]

/-- For a tail starting at a complete block, the block length cancels
against the denominator `k`. Both the convergence and the constant are explicit. -/
theorem geometric_tail (T : ℕ→ℝ) (m L : ℕ) (hm : 0 < m) (hL : 0 < L)
    (q : ℝ) (hq : 0≤q) (hq₁ : q<1)
    (h : ∀ k, m*L≤k → |T k|≤q^(k/m)) :
    Summable (fun j : ℕ => |T (j+m*L)|/(j+m*L:ℕ)) ∧
    (∑' j : ℕ, |T (j+m*L)|/(j+m*L:ℕ)) ≤ q^L/((L:ℝ)*(1-q)) := by
  let f (j : ℕ) := |T (j+m*L)|/(j+m*L:ℕ)
  have nonneg (j : ℕ) : 0≤f j := by dsimp [f]; positivity
  have point (i : ℕ) : f i ≤ (q^L/((m:ℝ)*L))*q^(i/m) := by
    have hi := h (i+m*L) (by omega)
    rw [Nat.add_mul_div_left _ _ hm,pow_add] at hi
    have den : (m:ℝ)*L ≤ (i+m*L:ℕ) := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) i]
    have pos : 0<(m:ℝ)*L := by positivity
    dsimp [f]
    calc _ ≤ (q^(i/m)*q^L)/((m:ℝ)*L) := div_le_div₀ (by positivity) hi pos den
         _ = _ := by ring
  have bounds (n : ℕ) : ∑ i ∈ range n, f i ≤ q^L/((L:ℝ)*(1-q)) := by
    calc _ ≤ ∑ i ∈ range n, (q^L/((m:ℝ)*L))*q^(i/m) := sum_le_sum (fun i _ => point i)
         _ = _ := (Finset.mul_sum ..).symm
         _ ≤ (q^L/((m:ℝ)*L))*((m:ℝ)/(1-q)) := mul_le_mul_of_nonneg_left (finite_block_bound q m n hm hq hq₁) (by positivity)
         _ = _ := by field_simp
  have hs := summable_of_sum_range_le nonneg bounds
  exact ⟨hs,le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall bounds)⟩

/-- The elementary factor two in the exponential tail bound. -/
theorem one_sub_exp_neg_ge_half {δ : ℝ} (hδ : 0<δ) (h₁ : δ≤1) : δ/2 ≤ 1-Real.exp (-δ) := by
  have hp := Real.exp_pos δ
  have h := Real.add_one_le_exp δ
  have hfrac : (Real.exp δ)⁻¹ ≤ (1+δ)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  rw [Real.exp_neg]
  have h₂ : δ/2 ≤ 1-(1+δ)⁻¹ := by
    have p : 0<1+δ := by linarith
    field_simp [p.ne']
    nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr h₁)]
  linarith

private theorem harmonic_bound (N : ℕ) : (∑ k ∈ Icc 1 N, ((k:ℝ)⁻¹)) ≤ 1+Real.log N := by
  have eq := harmonic_eq_sum_Icc (n:=N)
  have lifted : (harmonic N : ℝ) = ∑ k ∈ Icc 1 N, (k:ℝ)⁻¹ := by rw [eq]; push_cast; rfl
  rw [←lifted]; exact harmonic_le_one_add_log N

private theorem weighted_interval {s : Finset ℕ} {N : ℕ} (T : ℕ→ℝ) {a : ℝ} (ha : 0≤a)
    (hs : s⊆Icc 1 N) (hT : ∀ k ∈ s, |T k|≤a) :
    (∑ k ∈ s, |T k|/(k:ℝ)) ≤ a*(1+Real.log N) := by
  calc _ ≤ ∑ k ∈ s, a*(k:ℝ)⁻¹ := sum_le_sum (fun k hk => by rw [div_eq_mul_inv]; gcongr; exact hT k hk)
       _ = _ := (Finset.mul_sum ..).symm
       _ ≤ a*(∑ k ∈ Icc 1 N, (k:ℝ)⁻¹) := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)) ha
       _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_bound N) ha

/-- Combine short, medium, and long return estimates. `T k` is the signed
normalized deviation of the trace. Division by zero makes the `k=0` term zero. -/
theorem three_range_bound (T : ℕ→ℝ) (m K L : ℕ) (hm : 0 < m) (hL : 0 < L)
    (hK : K < m*L) (a b δ : ℝ) (ha : 0≤a) (hb : 0≤b) (hδ : 0<δ) (hδ₁ : δ≤1)
    (short : ∀ k, 1≤k → k≤K → |T k|≤a)
    (medium : ∀ k, K<k → k < m*L → |T k|≤b)
    (long : ∀ k, m*L≤k → |T k|≤Real.exp (-δ*(k/m:ℕ))) :
    Summable (fun k : ℕ => T k/(k:ℝ)) ∧
    |∑' k : ℕ, T k/(k:ℝ)| ≤ a*(1+Real.log K)+b*(1+Real.log (m*L:ℕ))+
      2*Real.exp (-δ*L)/((L:ℝ)*δ) := by
  let f (k : ℕ) := |T k|/(k:ℝ)
  let q := Real.exp (-δ)
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have gl (k : ℕ) (hk : m*L≤k) : |T k|≤q^(k/m) := by
    simpa only [q,← Real.exp_nat_mul,mul_comm (-δ)] using long k hk
  obtain ⟨htsum,ht⟩ := geometric_tail T m L hm hL q hq.le hq₁ gl
  have all : Summable f := (summable_nat_add_iff (m*L)).mp htsum
  have hsigned : Summable (fun k:ℕ => T k/(k:ℝ)) := by
    apply Summable.of_norm
    simpa [f,Real.norm_eq_abs,abs_div] using all
  refine ⟨hsigned,?_⟩
  have abs_le : |∑' k:ℕ, T k/(k:ℝ)| ≤ ∑' k:ℕ,f k := by
    simpa [f,Real.norm_eq_abs,abs_div] using (norm_tsum_le_tsum_norm hsigned.norm)
  have hzero : f 0=0 := by simp [f]
  have heq : (∑ i ∈ range (K+1),f i) = ∑ i ∈ Icc 1 K, f i := by
    rw [sum_range_succ',hzero,add_zero,←Finset.Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
    simp [Nat.add_comm]
  have hlo : ∑ i ∈ range (K+1),f i ≤ a*(1+Real.log K) := by
    rw [heq];exact weighted_interval T ha (by rfl) (fun k hk => short k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2)
  have hmid : ∑ i ∈ Ico (K+1) (m*L), f i ≤ b*(1+Real.log (m*L:ℕ)) := by
    apply weighted_interval T hb
    · intro i hi; simp only [mem_Ico,mem_Icc] at *; omega
    · intro k hk; exact medium k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2
  have hbefore : ∑ i ∈ range (m*L),f i ≤ a*(1+Real.log K)+b*(1+Real.log (m*L:ℕ)) := by
    rw [sum_Ico_eq_sub _ hK] at hmid; linarith
  have htail : q^L/((L:ℝ)*(1-q)) ≤ 2*Real.exp (-δ*L)/((L:ℝ)*δ) := by
    have hl : 0 < (L:ℝ) := by exact_mod_cast hL
    have he : q^L=Real.exp (-δ*L) := by change Real.exp (-δ)^L = _; rw [←Real.exp_nat_mul]; congr 1; ring
    rw [he]
    have hh : δ/2 ≤ 1-q := one_sub_exp_neg_ge_half hδ hδ₁
    apply (div_le_div_iff₀ (mul_pos hl (sub_pos.mpr hq₁)) (mul_pos hl hδ)).mpr
    nlinarith [mul_nonneg (mul_nonneg (Real.exp_pos (-δ*L)).le hl.le) (show 0≤2*(1-q)-δ by linarith)]
  apply abs_le.trans
  rw [←all.sum_add_tsum_nat_add (m*L)]
  exact add_le_add hbefore (ht.trans htail)

/-- The mixing cutoff used in the counting formula. -/
noncomputable def mixingBlocks (M δ : ℝ) : ℕ := ⌈(2*Real.log M+1)/δ⌉₊

/-- At the explicit logarithmic cutoff the geometric tail is at most `2/M²`. -/
theorem mixing_tail_le {M δ : ℝ} (hM : 1≤M) (hδ : 0<δ) :
    2*Real.exp (-δ*(mixingBlocks M δ:ℝ))/((mixingBlocks M δ:ℝ)*δ) ≤ 2/M^2 := by
  have hpos : 0<M := by linarith
  have hlog := Real.log_nonneg hM
  have hcut : 2*Real.log M+1≤(mixingBlocks M δ:ℝ)*δ :=
    (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hden : 1≤(mixingBlocks M δ:ℝ)*δ := by linarith
  have he : Real.exp (-δ*(mixingBlocks M δ:ℝ)) ≤ 1/M^2 := by
    calc _ ≤ Real.exp (-(Real.log M+Real.log M)) := Real.exp_le_exp.mpr (by linarith)
         _ = _ := by rw [Real.exp_neg,Real.exp_add,Real.exp_log hpos]; ring
  calc _ ≤ 2*Real.exp (-δ*(mixingBlocks M δ:ℝ)) := div_le_self (by positivity) hden
       _ ≤ 2*(1/M^2) := by gcongr
       _ = _ := by ring

/-- A direct interface for the normalized return trace of an `M`-state chain.
The hypotheses are exactly the three pointwise probability estimates. -/
theorem normalized_trace_bound (tr : ℕ→ℝ) (m K : ℕ) (M δ a b : ℝ)
    (hm : 0 < m) (hM : 1≤M) (hδ : 0<δ) (hδ₁ : δ≤1)
    (ha : 0≤a) (hb : 0≤b) (hK : K < m*mixingBlocks M δ)
    (nonneg : ∀ k, 0≤tr k)
    (short : ∀ k, 1≤k → k≤K → tr k/M≤a)
    (medium : ∀ k, K<k → k < m*mixingBlocks M δ → tr k/M≤b)
    (long : ∀ k, m*mixingBlocks M δ≤k → |tr k-1|≤M*Real.exp (-δ*(k/m:ℕ))) :
    Summable (fun k:ℕ => ((tr k-1)/M)/(k:ℝ)) ∧
    |∑' k:ℕ, ((tr k-1)/M)/(k:ℝ)| ≤ (a+1/M)*(1+Real.log K) +
      (b+1/M)*(1+Real.log (m*mixingBlocks M δ:ℕ)) + 2/M^2 := by
  have hpos : 0<M := by linarith
  have hL : 0 < mixingBlocks M δ := by
    apply Nat.ceil_pos.mpr; exact div_pos (by linarith [Real.log_nonneg hM]) hδ
  have small (k : ℕ) (w : ℝ) (hw : tr k/M≤w) : |(tr k-1)/M|≤w+1/M := by
    rw [sub_div]
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (div_nonneg (nonneg _) hpos.le),abs_of_nonneg (by positivity : 0≤1/M)]
    linarith
  have tail (k : ℕ) (hk : m*mixingBlocks M δ≤k) : |(tr k-1)/M|≤Real.exp (-δ*(k/m:ℕ)) := by
    rw [abs_div,abs_of_pos hpos];apply (div_le_iff₀ hpos).mpr; simpa [mul_comm] using long k hk
  obtain ⟨summ, bound⟩ := three_range_bound (fun k => (tr k-1)/M) m K (mixingBlocks M δ) hm hL hK
    (a+1/M) (b+1/M) δ (by positivity) (by positivity) hδ hδ₁
    (fun k h₁ h₂ => small k a (short k h₁ h₂)) (fun k h₁ h₂ => small k b (medium k h₁ h₂)) tail
  exact ⟨summ,bound.trans (add_le_add (le_refl _) (mixing_tail_le hM hδ))⟩

/-- Bound the harmonic horizon using only `M≤n^m` and `δ n^m≥1`. -/
theorem log_horizon_bound (m n : ℕ) (M δ : ℝ) (hm : 0 < m) (hmn : m≤n)
    (hM : 1≤M) (hδ : 0<δ) (hsize : M≤(n:ℝ)^m) (hd : 1≤(n:ℝ)^m*δ) :
    1+Real.log (m*mixingBlocks M δ:ℕ) ≤ (3*(m:ℝ)+1)*Real.log n + 3 := by
  have hn : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hpow : 1≤(n:ℝ)^m := one_le_pow₀ hn
  have hlog := Real.log_nonneg hM
  have hmlog : Real.log M ≤ (m:ℝ)*Real.log n := by
    have e := Real.log_le_log (by linarith : 0<M) hsize; rwa [Real.log_pow] at e
  have hx : 0≤2*Real.log M+1 := by linarith
  have ceil := Nat.ceil_lt_add_one (div_nonneg hx hδ.le)
  change (mixingBlocks M δ:ℝ)<(2*Real.log M+1)/δ+1 at ceil
  have divbound : (2*Real.log M+1)/δ≤(2*Real.log M+1)*(n:ℝ)^m := by
    apply (div_le_iff₀ hδ).mpr
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hd)]
  have hLsize : (mixingBlocks M δ:ℝ) ≤ (2*Real.log M+2)*(n:ℝ)^m := by nlinarith
  have hL : 0 < mixingBlocks M δ := Nat.ceil_pos.mpr (div_pos (by linarith) hδ)
  have hmul : (m*mixingBlocks M δ:ℕ) ≤ (n:ℝ)*((2*Real.log M+2)*(n:ℝ)^m) := by
    push_cast; exact mul_le_mul (by exact_mod_cast hmn) hLsize (by positivity) (by positivity)
  have hlogh := Real.log_le_log (by positivity : 0<((m*mixingBlocks M δ:ℕ):ℝ)) hmul
  have hA : 0<2*Real.log M+2 := by linarith
  have hp : 0<(n:ℝ)^m := by linarith
  rw [Real.log_mul (by linarith) (mul_pos hA hp).ne',Real.log_mul hA.ne' hp.ne',Real.log_pow] at hlogh
  have lx := Real.log_le_sub_one_of_pos hA
  linarith

/-- One small factor suffices to absorb the linear factor in the medium horizon.
There is no need for an additional Stirling estimate. -/
theorem spread_factorial (K : ℕ) (hK : 0 < K) : K*(K+1).factorial ≤ 4*K^K := by
  cases K with
  | zero => omega
  | succ j =>
    cases j with
    | zero => decide
    | succ j =>
      have aux (t : ℕ) (h : t≤j) : (t+2).factorial ≤ 2*(j+2)^t := by
        induction t with
        | zero => simp
        | succ t ih =>
          rw [show t+1+2=(t+2)+1 by omega,Nat.factorial_succ,pow_succ]
          calc _ ≤ (j+2)*(2*(j+2)^t) := Nat.mul_le_mul (by omega) (ih (by omega))
               _ = _ := by ring
      have h := aux j le_rfl
      change (j+2)*(j+2+1).factorial ≤ 4*(j+2)^(j+2)
      rw [Nat.factorial_succ,pow_succ,pow_succ]
      have h₁ := Nat.mul_le_mul_left ((j+2)*(j+3)) h
      have h₂ : 2*(j+3)≤4*(j+2) := by omega
      nlinarith [Nat.mul_le_mul_right ((j+2)*(j+2)^j) h₂]

private theorem succ_mul_pow_two (m : ℕ) : (m+1)*2^m≤8*m.factorial := by
  induction m with
  | zero => decide
  | succ m ih =>
    by_cases h : m<2
    · interval_cases m <;> decide
    have small : 2*(m+2)≤(m+1)*(m+1) := by nlinarith
    rw [Nat.factorial_succ,pow_succ]
    nlinarith [Nat.mul_le_mul_right (2^m) small,Nat.mul_le_mul_right (m+1) ih]

/-- `n·3^K/M≤8` for `M=m!`, `n=m+1`, `K=⌊m/3⌋`. -/
theorem factorial_recip_budget (m : ℕ) : (m+1)*3^(m/3)≤8*m.factorial := by
  have h : 3^(m/3) ≤ 2^m := by
    calc _ ≤ (2^3)^(m/3) := Nat.pow_le_pow_left (by decide) _
         _ = 2^(3*(m/3)) := by rw [pow_mul]
         _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.mul_le_mul_left (m+1) h).trans (succ_mul_pow_two m)

/-- The spread factor multiplied by `(m+1)·3^⌊m/3⌋` is uniformly bounded. -/
theorem spread_budget (m : ℕ) (hm : 3≤ m) :
    (m+1)*3^(m/3)*(m/3+1).factorial ≤ 24*(m+1)^(m/3) := by
  let K := m/3
  change (m+1)*3^K*(K+1).factorial ≤ 24*(m+1)^K
  have hK : 0<K := by dsimp [K]; omega
  have h₁ : m+1≤6*K := by dsimp [K]; omega
  have h₂ : 3*K≤ m+1 := by dsimp [K]; omega
  calc _ ≤ 6*(3^K*(K*(K+1).factorial)) := by nlinarith [Nat.mul_le_mul_right (3^K*(K+1).factorial) h₁]
       _ ≤ 24*(3*K)^K := by rw [mul_pow]; nlinarith [Nat.mul_le_mul_left (3^K) (spread_factorial K hK)]
       _ ≤ _ := Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left h₂ K)

/-- Explicit normalized logarithmic error estimate, from the three return
hypotheses alone. The constant is independent of the number of symbols.
The short-return assumption is stated with the slightly weaker floor exponent. -/
theorem permutation_trace_bound (m : ℕ) (hm : 3≤ m) (tr : ℕ→ℝ)
    (nonneg : ∀ k, 0≤tr k)
    (short : ∀ k, 1≤k → k≤ m/3 → tr k/(m.factorial:ℝ) ≤ 1/(3:ℝ)^(m/3))
    (medium : ∀ k, m/3<k → tr k/(m.factorial:ℝ) ≤ ((m/3+1).factorial:ℝ)/(m+1:ℕ)^(m/3))
    (long : ∀ k, |tr k-1| ≤ (m.factorial:ℝ)*Real.exp (-((m.factorial:ℝ)/(m+1:ℕ)^m)*(k/m:ℕ))) :
    Summable (fun k:ℕ => ((tr k-1)/(m.factorial:ℝ))/(k:ℝ)) ∧
    |∑' k:ℕ, ((tr k-1)/(m.factorial:ℝ))/(k:ℝ)| ≤
      128*(1+Real.log (m+1:ℕ))/(3:ℝ)^(m/3) := by
  let n := m+1
  let K := m/3
  let M : ℝ := m.factorial
  let S := (3:ℝ)^K
  let δ : ℝ := M/(n:ℝ)^m
  let b : ℝ := ((K+1).factorial:ℝ)/(n:ℝ)^K
  have hn : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by dsimp [n];omega)
  have hmp : 0 < m := by omega
  have hMn : 1≤M := by dsimp only [M]; exact_mod_cast (show 1 ≤ m.factorial from Nat.factorial_pos m)
  have hMp : 0<M := by linarith
  have hnp : 0<(n:ℝ) := by linarith
  have hS : 0<S := by positivity
  have hb : 0≤b := by dsimp [b]; positivity
  have hsz : M≤(n:ℝ)^m := by dsimp only [M,n]; exact_mod_cast (Nat.factorial_le_pow m).trans (Nat.pow_le_pow_left (Nat.le_succ m) m)
  have hd : 0<δ := div_pos hMp (pow_pos hnp _)
  have hd₁ : δ≤1 := by dsimp [δ]; exact (div_le_one₀ (pow_pos hnp _)).mpr hsz
  have hmix : 1≤(n:ℝ)^m*δ := by dsimp [δ]; field_simp; exact hMn
  have hL : 0 < mixingBlocks M δ := Nat.ceil_pos.mpr (div_pos (by linarith [Real.log_nonneg hMn]) hd)
  have hcut : K < m*mixingBlocks M δ := by
    have hh : m ≤ m*mixingBlocks M δ := Nat.le_mul_of_pos_right m hL
    dsimp [K]; omega
  have med (k : ℕ) (hk : K<k) (_ : k < m*mixingBlocks M δ) : tr k/M≤b := by
    exact medium k hk
  have lng (k : ℕ) (_ : m*mixingBlocks M δ≤k) : |tr k-1|≤M*Real.exp (-δ*(k/m:ℕ)) := long k
  obtain ⟨hs,raw⟩ := normalized_trace_bound tr m K M δ (1/S) b hmp hMn hd hd₁
    (by positivity) hb hcut nonneg short med lng
  refine ⟨hs,?_⟩
  change |∑' k:ℕ, ((tr k-1)/M)/(k:ℝ)| ≤ 128*(1+Real.log n)/S
  have hlog := Real.log_nonneg hn
  have x1 : (n:ℝ)*S ≤ 8*M := by dsimp only [n,S,K,M]; exact_mod_cast factorial_recip_budget m
  have x2 : (n:ℝ)*b*S ≤ 24 := by
    have hraw : (n:ℝ)*S*((K+1).factorial:ℝ) ≤ 24*(n:ℝ)^K := by dsimp only [n,S,K]; exact_mod_cast spread_budget m hm
    dsimp only [b]
    field_simp [hnp.ne']; nlinarith
  have y1 : 1/M≤8/S := by
    apply (div_le_div_iff₀ hMp hS).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) hS.le]
  have y2 : (b+1/M)*(n:ℝ)≤32/S := by
    apply (le_div_iff₀ hS).mpr
    have term : (n:ℝ)*S/M≤8 := (div_le_iff₀ hMp).mpr x1
    linarith [show (b+1/M)*(n:ℝ)*S = (n:ℝ)*b*S+(n:ℝ)*S/M by ring]
  have y3 : 2/M^2 ≤ 16/S := by
    have h : 1/M^2 ≤ 1/M := by gcongr; nlinarith
    calc _ = 2*(1/M^2) := by ring
         _ ≤ 2*(1/M) := by gcongr
         _ ≤ 2*(8/S) := by gcongr
         _ = _ := by ring
  have hKp : 0 < K := by dsimp [K]; omega
  have hlogK : Real.log K ≤ Real.log n := Real.log_le_log (by positivity) (by exact_mod_cast (show K≤n by dsimp [K,n];omega))
  have horizon := log_horizon_bound m n M δ hmp (by dsimp [n];omega) hMn hd hsz hmix
  have horizon' : 1+Real.log (m*mixingBlocks M δ:ℕ) ≤ 3*(n:ℝ)*(1+Real.log n) := by
    have hnval : (n:ℝ)=(m:ℝ)+1 := by simp [n]
    simp only [hnval] at hlog horizon ⊢
    nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  have bnd1 : (1/S+1/M)*(1+Real.log K) ≤ (9/S)*(1+Real.log n) := by
    calc _ ≤ (1/S+1/M)*(1+Real.log n) := by gcongr
         _ ≤ _ := by
           apply mul_le_mul_of_nonneg_right _ (by linarith)
           calc 1/S+1/M ≤ 1/S+8/S := by gcongr
                _ = 9/S := by ring
  have bnd2 : (b+1/M)*(1+Real.log (m*mixingBlocks M δ:ℕ)) ≤ (96/S)*(1+Real.log n) := by
    calc _ ≤ (b+1/M)*(3*(n:ℝ)*(1+Real.log n)) := mul_le_mul_of_nonneg_left horizon' (by positivity)
         _ = 3*((b+1/M)*(n:ℝ))*(1+Real.log n) := by ring
         _ ≤ 3*(32/S)*(1+Real.log n) := by gcongr
         _ = _ := by ring
  have y4 : 16/S≤(16/S)*(1+Real.log n) := by nlinarith [mul_nonneg (by positivity : 0≤16/S) hlog]
  apply raw.trans
  have last : (9/S)*(1+Real.log n)+(96/S)*(1+Real.log n)+(16/S)*(1+Real.log n) ≤ 128*(1+Real.log n)/S := by
    field_simp [hS]; nlinarith
  linarith

private theorem floor_exponent (m : ℕ) :
    (3:ℝ)^(-(m:ℝ)/3) ≤ 1/(3:ℝ)^(m/3) ∧
    1/(3:ℝ)^(m/3) ≤ 3*(3:ℝ)^(-(m:ℝ)/3) := by
  have h₀ : (m/3:ℕ) * (3:ℝ) ≤ (m:ℝ) := by exact_mod_cast (show (m/3)*3 ≤ m by omega)
  have h₁ : (m:ℝ) ≤ ((m/3:ℕ):ℝ)*3+3 := by exact_mod_cast (show m≤(m/3)*3+3 by omega)
  have lo : (3:ℝ)^(m/3) ≤ (3:ℝ)^((m:ℝ)/3) := by
    rw [←Real.rpow_natCast]; apply Real.rpow_le_rpow_of_exponent_le (by norm_num); linarith
  have hi : (3:ℝ)^((m:ℝ)/3) ≤ (3:ℝ)^(m/3)*3 := by
    calc _ ≤ (3:ℝ)^(((m/3:ℕ):ℝ)+1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
         _ = _ := by rw [Real.rpow_add (by norm_num),Real.rpow_natCast,Real.rpow_one]
  rw [show -(m:ℝ)/3 = -((m:ℝ)/3) by ring, Real.rpow_neg (by norm_num)]
  constructor
  · rw [one_div]; exact inv_anti₀ (by positivity) lo
  · rw [←div_eq_mul_inv]; exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)

/-- The paper's normalized error with an explicit absolute constant. The
geometric variable `δ` is `(m!)/(m+1)^m` and the state count is `m!`. -/
theorem explicit_normalized_error (m : ℕ) (hm : 3 ≤ m) (tr : ℕ→ℝ)
    (nonneg : ∀ k, 0≤tr k)
    (short : ∀ k, 1≤k → k≤ m/3 → tr k/(m.factorial:ℝ) ≤ (3:ℝ)^(-(m:ℝ)/3))
    (medium : ∀ k, m/3<k → tr k/(m.factorial:ℝ) ≤ ((m/3+1).factorial:ℝ)/(m+1:ℕ)^(m/3))
    (long : ∀ k, |tr k-1|≤(m.factorial:ℝ)*Real.exp (-((m.factorial:ℝ)/(m+1:ℕ)^m)*(k/m:ℕ))) :
    Summable (fun k:ℕ => ((tr k-1)/(m.factorial:ℝ))/(k:ℝ)) ∧
    |∑' k:ℕ, ((tr k-1)/(m.factorial:ℝ))/(k:ℝ)| ≤
      768*(3:ℝ)^(-(m:ℝ)/3)*Real.log (m+1:ℕ) := by
  obtain ⟨lo,hi⟩ := floor_exponent m
  obtain ⟨hs,h⟩ := permutation_trace_bound m hm tr nonneg (fun k hk hK => (short k hk hK).trans lo) medium long
  refine ⟨hs,h.trans ?_⟩
  have ln : 1≤Real.log (m+1:ℕ) := (Real.le_log_iff_exp_le (by positivity)).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast (show 3≤ m+1 by omega)))
  calc _ = 128*(1+Real.log (m+1:ℕ))*(1/(3:ℝ)^(m/3)) := by ring
       _ ≤ 128*(2*Real.log (m+1:ℕ))*(3*(3:ℝ)^(-(m:ℝ)/3)) := by gcongr; linarith
       _ = _ := by ring

/-- The same estimate as an asymptotic statement for a family of return traces. -/
theorem normalized_error_isBigO (tr : ℕ → ℕ → ℝ)
    (nonneg : ∀ m ≥ 3, ∀ k, 0 ≤ tr m k)
    (short : ∀ m ≥ 3, ∀ k, 1 ≤ k → k ≤ m/3 → tr m k / (m.factorial : ℝ) ≤ (3 : ℝ)^(-(m : ℝ)/3))
    (medium : ∀ m ≥ 3, ∀ k, m/3 < k → tr m k / (m.factorial : ℝ) ≤ ((m/3+1).factorial : ℝ)/(m+1 : ℕ)^(m/3))
    (long : ∀ m ≥ 3, ∀ k, |tr m k-1| ≤ (m.factorial : ℝ)*Real.exp (-((m.factorial : ℝ)/(m+1 : ℕ)^m)*(k/m : ℕ))) :
    (fun m : ℕ => ∑' k : ℕ, ((tr m k-1)/(m.factorial : ℝ))/(k : ℝ)) =O[atTop]
      (fun m : ℕ => (3 : ℝ)^(-(m : ℝ)/3)*Real.log (m+1 : ℕ)) := by
  apply Asymptotics.IsBigO.of_bound 768
  filter_upwards [eventually_ge_atTop 3] with m hm
  have h := (explicit_normalized_error m hm (tr m) (nonneg m hm) (short m hm) (medium m hm) (long m hm)).2
  have logpos : 0 ≤ Real.log (m+1 : ℕ) := Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 m)
  have rhs : 0 ≤ (3 : ℝ)^(-(m : ℝ)/3)*Real.log (m+1 : ℕ) := mul_nonneg (Real.rpow_nonneg (by norm_num) _) logpos
  simpa only [Real.norm_eq_abs, abs_of_nonneg rhs, mul_assoc] using h

end Tail
end Overlap