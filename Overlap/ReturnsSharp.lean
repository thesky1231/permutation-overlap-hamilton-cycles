import Overlap.Returns

open Finset

namespace Overlap

private def firstIndex {r : ℕ} (h : 3 ≤ r) : Fin r := ⟨0, by omega⟩
private def secondIndex {r : ℕ} (h : 3 ≤ r) : Fin r := ⟨1, by omega⟩

private theorem firstIndex_lt {r : ℕ} (h : 3 ≤ r) : firstIndex h < secondIndex h := by
  change 0 < 1
  decide

/-- One representative from each pair of internal rankings related by swapping
the first two inputs. -/
private abbrev HalfPerm {r : ℕ} (h : 3 ≤ r) :=
  {p : Equiv.Perm (Fin r) // p (firstIndex h) < p (secondIndex h)}

private theorem halfPerm_card {r : ℕ} (h : 3 ≤ r) :
    2 * Fintype.card (HalfPerm h) = r.factorial := by
  let P (p : Equiv.Perm (Fin r)) := p (firstIndex h) < p (secondIndex h)
  let s := Equiv.swap (firstIndex h) (secondIndex h)
  have hne := ne_of_lt (firstIndex_lt h)
  have hs (p : Equiv.Perm (Fin r)) : P (s.trans p) ↔ ¬ P p := by
    dsimp [P,s]
    rw [Equiv.swap_apply_left,Equiv.swap_apply_right]
    exact ⟨fun hl hr => (not_lt_of_gt hl) hr,
      fun hn => lt_of_le_of_ne (le_of_not_gt hn) (fun hh => hne (p.injective hh.symm))⟩
  have hss (p : Equiv.Perm (Fin r)) : s.trans (s.trans p) = p := by
    apply Equiv.ext
    intro i
    change p (s (s i)) = p i
    simp [s]
  let e : {p // P p} ≃ {p // ¬ P p} :=
    { toFun := fun p => ⟨s.trans p.val, fun hp => (hs _).mp hp p.property⟩
      invFun := fun p => ⟨s.trans p.val, (hs _).mpr p.property⟩
      left_inv := fun p => Subtype.ext (hss p.val)
      right_inv := fun p => Subtype.ext (hss p.val) }
  have hc := Fintype.card_congr e
  have hd := Fintype.card_subtype_compl P
  have hp := Fintype.card_subtype_le P
  rw [Fintype.card_perm,Fintype.card_fin] at hp
  rw [Fintype.card_perm,Fintype.card_fin] at hd
  change 2 * Fintype.card {p // P p} = _
  calc
    2 * Fintype.card {p // P p} =
        Fintype.card {p // P p} + Fintype.card {p // ¬ P p} := by
      rw [two_mul, ←hc]
    _ = r.factorial := by rw [hd, Nat.add_sub_of_le hp]

private theorem halfPerm_large {r : ℕ} (h : 3 ≤ r) :
    3^r ≤ (Fintype.card (HalfPerm h))^3 := by
  have top (r : ℕ) (h : 3 ≤ r) : 8*3^r ≤ r.factorial^3 := by
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases e : r=2
      · subst r; decide
      · have hr : 3 ≤ r := by omega
        rw [pow_succ,Nat.factorial_succ,mul_pow]
        calc
          8*(3^r*3) = 8*3^r*3 := (Nat.mul_assoc _ _ _).symm
          _ ≤ r.factorial^3*3 := Nat.mul_le_mul_right _ (ih hr)
          _ ≤ r.factorial^3*(r+1)^3 := Nat.mul_le_mul_left _ (by
            exact le_trans (by decide : 3 ≤ 3^3) (Nat.pow_le_pow_left (by omega) 3))
          _ = (r+1)^3*r.factorial^3 := Nat.mul_comm _ _
  have ht := top r h
  rw [←halfPerm_card h,mul_pow] at ht
  omega

private theorem permutations_eq_of_orders {r : ℕ} (σ τ : Equiv.Perm (Fin r))
    (he : ∀ i j, σ i < σ j ↔ τ i < τ j) : σ=τ := by
  have hm : StrictMono (fun a => τ (σ.symm a)) := by
    intro a b hab
    apply (he _ _).mp
    simpa using hab
  apply Equiv.ext
  intro i
  simpa using (congrFun hm.eq_id (σ i)).symm

private theorem block_reordering_unique {r : ℕ} (h : 3 ≤ r)
    (f g : Fin r → ℕ) (hf : StrictMono f ∨ StrictAnti f) (hg : StrictMono g ∨ StrictAnti g)
    (σ τ : HalfPerm h) (he : ∀ i, f (σ.val i) = g (τ.val i)) : σ.val=τ.val := by
  have increasing_decreasing (hf : StrictMono f) (hg : StrictAnti g) : False :=
    (not_lt_of_gt (hg τ.property)) (by
      simpa only [he] using hf σ.property)
  have decreasing_increasing (hf : StrictAnti f) (hg : StrictMono g) : False :=
    (not_lt_of_gt (hg τ.property)) (by
      simpa only [he] using hf σ.property)
  rcases hf with hf|hf <;> rcases hg with hg|hg
  · apply permutations_eq_of_orders
    intro i j
    have h1 := hf.lt_iff_lt (a := σ.val i) (b := σ.val j)
    have h2 := hg.lt_iff_lt (a := τ.val i) (b := τ.val j)
    exact h1.symm.trans ((by simp only [he] :
      f (σ.val i) < f (σ.val j) ↔ g (τ.val i) < g (τ.val j)).trans h2)
  · exact (increasing_decreasing hf hg).elim
  · exact (decreasing_increasing hf hg).elim
  · apply permutations_eq_of_orders
    intro i j
    have h1 := hf.lt_iff_gt (a := σ.val j) (b := σ.val i)
    have h2 := hg.lt_iff_gt (a := τ.val j) (b := τ.val i)
    exact h1.symm.trans ((by simp only [he] :
      f (σ.val j) < f (σ.val i) ↔ g (τ.val j) < g (τ.val i)).trans h2)

/-- Internal block reorderings inject disjointly into all permutations. This
gives the full-factorial bound without a random independence assumption. -/
theorem card_monotone_blocks {m : ℕ} {B : Type*} [Fintype B] (r : B → ℕ)
    (h : ∀ b, 3 ≤ r b) (e : (Σ b, Fin (r b)) ↪ Fin m)
    (S : Finset (Equiv.Perm (Fin m)))
    (hS : ∀ p ∈ S, ∀ b, StrictMono (fun j => p (e ⟨b,j⟩)) ∨
      StrictAnti (fun j => p (e ⟨b,j⟩))) :
    3^(∑ b, r b) * S.card^3 ≤ m.factorial^3 := by
  classical
  let BPerm := ∀ b, HalfPerm (h b)
  let F : BPerm × S → Equiv.Perm (Fin m) :=
    fun x => (Equiv.Perm.viaEmbedding (Equiv.sigmaCongrRight (fun b => (x.1 b).val)) e).trans x.2.val
  have hF : Function.Injective F := by
    rintro ⟨σ,p⟩ ⟨τ,q⟩ heq
    have he : σ=τ := by
      funext b
      apply Subtype.ext
      have hp := hS p.val p.property b
      have hq := hS q.val q.property b
      have hp' : StrictMono (fun j => (p.val (e ⟨b,j⟩)).val) ∨
          StrictAnti (fun j => (p.val (e ⟨b,j⟩)).val) := hp
      have hq' : StrictMono (fun j => (q.val (e ⟨b,j⟩)).val) ∨
          StrictAnti (fun j => (q.val (e ⟨b,j⟩)).val) := hq
      apply block_reordering_unique (h b) _ _ hp' hq'
      intro j
      have hx := congrArg Fin.val (Equiv.congr_fun heq (e ⟨b,j⟩))
      simpa [F,Equiv.Perm.viaEmbedding_apply] using hx
    subst τ
    have hpq : p.val=q.val := by
      apply Equiv.ext
      intro a
      obtain ⟨b,rfl⟩ := (Equiv.Perm.viaEmbedding (Equiv.sigmaCongrRight (fun b => (σ b).val)) e).surjective a
      exact Equiv.congr_fun heq b
    exact congrArg (fun y => (σ,y)) (Subtype.ext hpq)
  have hc := Fintype.card_le_of_injective F hF
  have hd : (∏ b, Fintype.card (HalfPerm (h b))) * S.card ≤ m.factorial := by
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_perm,Fintype.card_fin] at hc
    simpa [BPerm,Fintype.card_pi] using hc
  have hp : 3^(∑ b, r b) ≤ (∏ b, Fintype.card (HalfPerm (h b)))^3 := by
    rw [←Finset.prod_pow_eq_pow_sum,←Finset.prod_pow]
    exact Finset.prod_le_prod' (fun b _ => halfPerm_large (h b))
  calc
    3^(∑ b, r b)*S.card^3 ≤ (∏ b, Fintype.card (HalfPerm (h b)))^3*S.card^3 :=
      Nat.mul_le_mul_right _ hp
    _ = ((∏ b, Fintype.card (HalfPerm (h b)))*S.card)^3 := (mul_pow ..).symm
    _ ≤ m.factorial^3 := Nat.pow_le_pow_left hd 3

private def chainLength (m k : ℕ) (b : Fin k) : ℕ :=
  (m-1-b.val)/k+1

private theorem chainLength_ge_three {m k : ℕ} (hk : 0 < k) (hkm : 3*k ≤ m)
    (b : Fin k) : 3 ≤ chainLength m k b := by
  have hi := b.isLt
  have hprod : 2*k ≤ m-1-b.val := by omega
  have hdiv := (Nat.le_div_iff_mul_le hk).mpr hprod
  change 3 ≤ (m-1-b.val)/k+1
  omega

private def residueEmbedding {m k : ℕ} (hk : 0 < k) (hkm : 3*k ≤ m) :
    (Σ b : Fin k, Fin (chainLength m k b)) ↪ Fin m where
  toFun x := ⟨x.1.val+x.2.val*k, by
    have hb := x.1.isLt
    have hx : x.2.val ≤ (m-1-x.1.val)/k := by
      have ht := x.2.isLt
      unfold chainLength at ht
      omega
    have h := (Nat.le_div_iff_mul_le hk).mp hx
    omega⟩
  inj' := by
    rintro ⟨b,i⟩ ⟨c,j⟩ he
    have hv : b.val+i.val*k = c.val+j.val*k := congrArg Fin.val he
    have hb : b=c := by
      apply Fin.ext
      have hh := congrArg (fun n : ℕ => n%k) hv
      rw [Nat.mul_comm i.val k, Nat.mul_comm j.val k, Nat.add_mul_mod_self_left,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt, Nat.mod_eq_of_lt c.isLt] at hh
      exact hh
    subst c
    have hi : i=j := by
      apply Fin.ext
      have hh := congrArg (fun n : ℕ => n/k) hv
      rw [Nat.mul_comm i.val k, Nat.mul_comm j.val k, Nat.add_mul_div_left _ _ hk,
        Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt b.isLt, Nat.zero_add, Nat.zero_add] at hh
      exact hh
    subst j
    rfl

private theorem residueEmbedding_surj {m k : ℕ} (hk : 0 < k) (hkm : 3*k ≤ m) :
    Function.Surjective (residueEmbedding hk hkm) := by
  intro i
  let b : Fin k := ⟨i.val%k, Nat.mod_lt _ hk⟩
  have he : b.val+(i.val/k)*k = i.val := by
    change i.val%k+(i.val/k)*k = i.val
    rw [Nat.mul_comm (i.val/k) k]
    exact Nat.mod_add_div _ _
  have hjprod : (i.val/k)*k ≤ m-1-b.val := by
    have hi := i.isLt
    omega
  have hjdiv := (Nat.le_div_iff_mul_le hk).mpr hjprod
  let j : Fin (chainLength m k b) := ⟨i.val/k, by
    change i.val/k < (m-1-b.val)/k+1
    omega⟩
  refine ⟨⟨b,j⟩, Fin.ext ?_⟩
  exact he

/-- Exact exponential factor for every short return: after cubing, the
factor on the left is (3^m), with no loss from rounding each chain. -/
theorem cardinal_short_returns_sharp {m k : ℕ} (hk : 0 < k) (hkm : 3*k ≤ m)
    (S : Finset (Equiv.Perm (Fin m)))
    (h : ∀ p ∈ S, PreservesComparisons (permutationWindow p) m k) :
    3^m * S.card^3 ≤ m.factorial^3 := by
  let r := chainLength m k
  let e := residueEmbedding hk hkm
  have hc : (∑ b : Fin k, r b) = m := by
    have he := Fintype.card_congr (Equiv.ofBijective e ⟨e.injective,residueEmbedding_surj hk hkm⟩)
    simpa [Fintype.card_sigma] using he
  rw [show 3^m = 3^(∑ b : Fin k, r b) by rw [hc]]
  apply card_monotone_blocks r (chainLength_ge_three hk hkm) e S
  intro p hp b
  rcases residue_chain_monotone _ hk (permutationWindow_injOn p) (h p hp) b.val with hm | hm
  · left
    intro i j hij
    change (p (e ⟨b,i⟩)).val < (p (e ⟨b,j⟩)).val
    rw [←permutationWindow_inside,←permutationWindow_inside]
    exact hm hij (e ⟨b,j⟩).isLt
  · right
    intro i j hij
    change (p (e ⟨b,j⟩)).val < (p (e ⟨b,i⟩)).val
    rw [←permutationWindow_inside,←permutationWindow_inside]
    exact hm hij (e ⟨b,j⟩).isLt

/-- The sharp early-time upper bound on the averaged diagonal return
probability. It suffices that every nonzero diagonal entry comes from a
closed walk and hence preserves the surviving comparisons. -/
theorem trace_short_returns_sharp {m k : ℕ} (hk : 0 < k) (hkm : 3*k ≤ m)
    (P : Matrix (Equiv.Perm (Fin m)) (Equiv.Perm (Fin m)) ℝ)
    (hprob : ∀ p, 0 ≤ P p p ∧ P p p ≤ 1)
    (h : ∀ p, P p p ≠ 0 → PreservesComparisons (permutationWindow p) m k) :
    Matrix.trace P / (m.factorial:ℝ) ≤ (3:ℝ)^(-(m:ℝ)/3) := by
  classical
  let S := Finset.univ.filter (fun p => P p p ≠ 0)
  have hcard := cardinal_short_returns_sharp hk hkm S
    (fun p hp => h p (Finset.mem_filter.mp hp).2)
  have ht : (∑ p ∈ S, P p p) = Matrix.trace P := by
    unfold Matrix.trace
    apply Finset.sum_subset (Finset.subset_univ _)
    intro p _ hn
    by_contra he
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
  have htr : Matrix.trace P ≤ (S.card:ℝ) := calc
    _ ≤ ∑ p ∈ S, (1:ℝ) := by
      rw [←ht]
      exact Finset.sum_le_sum (fun p _ => (hprob p).2)
    _ = _ := by simp
  have hn : 0 ≤ Matrix.trace P := by
    rw [←ht]
    exact Finset.sum_nonneg (fun p _ => (hprob p).1)
  have hc : (3:ℝ)^m * (Matrix.trace P)^3 ≤ (m.factorial:ℝ)^3 := calc
    _ ≤ (3:ℝ)^m * (S.card:ℝ)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn htr 3) (by positivity)
    _ ≤ _ := by exact_mod_cast hcard
  have hh : (((m.factorial:ℝ)*(3:ℝ)^(-(m:ℝ)/3))^3) =
      (m.factorial:ℝ)^3/(3:ℝ)^m := by
    rw [mul_pow, ←Real.rpow_mul_natCast (by norm_num : 0 ≤ (3:ℝ)), Nat.cast_ofNat,
      show -(m:ℝ)/3*3 = -(m:ℝ) by ring, Real.rpow_neg (by norm_num), Real.rpow_natCast, div_eq_mul_inv]
  have hu : Matrix.trace P ≤ (m.factorial:ℝ)*(3:ℝ)^(-(m:ℝ)/3) := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    rw [hh]
    exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hc)
  exact (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos m)).mpr (by simpa only [mul_comm] using hu)

end Overlap

#print axioms Overlap.card_monotone_blocks
#print axioms Overlap.cardinal_short_returns_sharp
#print axioms Overlap.trace_short_returns_sharp
