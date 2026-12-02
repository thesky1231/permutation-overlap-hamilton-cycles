import Mathlib

namespace Overlap

variable {α : Type*} [LinearOrder α]

/-- The surviving part of a window which returns to its initial relative order
after `k` shifts preserves every strict comparison. -/
def PreservesComparisons (a : ℕ → α) (m k : ℕ) : Prop :=
  ∀ i j : ℕ, i+k < m → j+k < m →
    (a i < a j ↔ a (i+k) < a (j+k))

/-- Every consecutive comparison in one residue chain agrees with its first one. -/
theorem chain_adjacent (a : ℕ → α) {m k : ℕ} (h : PreservesComparisons a m k)
    (r i : ℕ) (hi : r+(i+1)*k < m) :
    a r < a (r+k) ↔ a (r+i*k) < a (r+(i+1)*k) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have he : r+(i+1+1)*k = (r+(i+1)*k)+k := by ring
    have hf : r+(i+1)*k = (r+i*k)+k := by ring
    have hb : r+(i+1)*k < m := by omega
    exact (ih hb).trans (by simpa only [←hf, ←he] using h (r+i*k) (r+(i+1)*k) (by omega) (by omega))

private theorem chain_order_of_adjacent (a : ℕ → α) {m k r : ℕ}
    (step : ∀ i, r+(i+1)*k < m → a (r+i*k) < a (r+(i+1)*k))
    {i j : ℕ} (hij : i < j) (hj : r+j*k < m) :
    a (r+i*k) < a (r+j*k) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hs := step j hj
    by_cases e : i=j
    · simpa only [e] using hs
    · have hle : r+j*k ≤ r+(j+1)*k := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
      exact (ih (by omega) (lt_of_le_of_lt hle hj)).trans hs

/-- For a return path with pairwise distinct window entries, each residue chain
is increasing or decreasing, with a single choice of direction for the chain. -/
theorem residue_chain_monotone (a : ℕ → α) {m k : ℕ} (hk : 0 < k)
    (hd : Set.InjOn a {i | i < m}) (h : PreservesComparisons a m k) (r : ℕ) :
    (∀ ⦃i j : ℕ⦄, i < j → r+j*k < m → a (r+i*k) < a (r+j*k)) ∨
    (∀ ⦃i j : ℕ⦄, i < j → r+j*k < m → a (r+j*k) < a (r+i*k)) := by
  by_cases hr : a r < a (r+k)
  · exact Or.inl (fun _ _ hij hj =>
      chain_order_of_adjacent a (fun i hi => (chain_adjacent a h r i hi).mp hr) hij hj)
  · right
    intro i j hij hj
    let b : ℕ → αᵒᵈ := a
    have step (l : ℕ) (hl : r+(l+1)*k < m) : b (r+l*k) < b (r+(l+1)*k) := by
      have hn : ¬ a (r+l*k) < a (r+(l+1)*k) := fun hc =>
        hr ((chain_adjacent a h r l hl).mpr hc)
      have he : r+(l+1)*k = r+l*k+k := by ring
      have hne : r+(l+1)*k ≠ r+l*k := by omega
      have ha : a (r+(l+1)*k) ≠ a (r+l*k) := fun e =>
        hne (hd hl (show r+l*k < m by omega) e)
      exact lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm ha)
    exact chain_order_of_adjacent b step hij hj

/-- The comparisons in three consecutive entries of a residue chain have equal
sign, even without an injectivity assumption on the whole window. -/
theorem return_triple (a : ℕ → α) {m k : ℕ} (h : PreservesComparisons a m k)
    {i : ℕ} (hi : i+k+k < m) :
    a i < a (i+k) ↔ a (i+k) < a (i+k+k) :=
  h i (i+k) (by omega) hi

/-- A sequence of windows whose adjacent windows agree on the overlap. -/
def ShiftsAgree (a : ℕ → ℕ → α) (m k : ℕ) : Prop :=
  ∀ t < k, ∀ i j : ℕ, i+1 < m → j+1 < m →
    (a (t+1) i < a (t+1) j ↔ a t (i+1) < a t (j+1))

theorem shifts_comparison (a : ℕ → ℕ → α) {m k : ℕ}
    (h : ShiftsAgree a m k) {i j : ℕ} (hi : i+k < m) (hj : j+k < m) :
    a k i < a k j ↔ a 0 (i+k) < a 0 (j+k) := by
  induction k generalizing i j with
  | zero => simp
  | succ k ih =>
    exact (h k (by omega) i j (by omega) (by omega)).trans (by
      simpa only [show i+1+k=i+(k+1) by omega, show j+1+k=j+(k+1) by omega] using
        ih (fun _ ht => h _ (by omega)) (show i+1+k < m by omega) (show j+1+k < m by omega))

theorem closed_walk_preserves (a : ℕ → ℕ → α) {m k : ℕ}
    (h : ShiftsAgree a m k) (he : ∀ i < m, a k i = a 0 i) :
    PreservesComparisons (a 0) m k := by
  intro i j hi hj
  simpa only [he i (by omega), he j (by omega)] using shifts_comparison a h hi hj

/-- Strict monotonicity of an ordered triple. -/
def TripleMonotone (f : Fin 3 → α) : Prop :=
  (f 0 < f 1 ∧ f 1 < f 2) ∨ (f 2 < f 1 ∧ f 1 < f 0)

instance (f : Fin 3 → α) : Decidable (TripleMonotone f) := by
  unfold TripleMonotone
  infer_instance

private theorem rotation_unique (f g : Fin 3 → α) (hf : TripleMonotone f)
    (hg : TripleMonotone g) {r s : Fin 3} (h : ∀ i, f (i+r) = g (i+s)) : r = s := by
  fin_cases r <;> fin_cases s <;> try rfl
  all_goals
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    norm_num [Fin.add_def] at h0 h1 h2
    rcases hf with ⟨a,b⟩ | ⟨a,b⟩ <;>
      rcases hg with ⟨c,d⟩ | ⟨c,d⟩ <;>
      grind

private def rotateBlocks {B : Type*} (r : B → Fin 3) : Equiv.Perm (B × Fin 3) where
  toFun p := (p.1, p.2+r p.1)
  invFun p := (p.1, p.2-r p.1)
  left_inv p := by simp
  right_inv p := by simp

def monotoneTriples {m : ℕ} {B : Type*} [Fintype B] (e : B × Fin 3 ↪ Fin m) :
    Finset (Equiv.Perm (Fin m)) :=
  Finset.univ.filter (fun p => ∀ i, TripleMonotone (fun j => p (e (i,j))))

/-- For disjoint ordered triples, at most one third per triple of all
permutations are monotone on all the triples. -/
theorem card_monotone_triples {m : ℕ} {B : Type*} [Fintype B] (e : B × Fin 3 ↪ Fin m) :
    3^(Fintype.card B) * (monotoneTriples e).card ≤ m.factorial := by
  classical
  let good := monotoneTriples e
  let F : ((B → Fin 3) × good) → Equiv.Perm (Fin m) :=
    fun x => ((rotateBlocks x.1).viaEmbedding e).trans x.2.val
  have hF : Function.Injective F := by
    rintro ⟨r,p⟩ ⟨s,q⟩ heq
    have hp := (Finset.mem_filter.mp (show p.val ∈ monotoneTriples e from p.property)).2
    have hq := (Finset.mem_filter.mp (show q.val ∈ monotoneTriples e from q.property)).2
    have hr : r=s := by
      funext i
      apply rotation_unique _ _ (hp i) (hq i)
      intro j
      have eq := Equiv.congr_fun heq (e (i,j))
      simpa [F, Equiv.Perm.viaEmbedding_apply, rotateBlocks] using eq
    subst s
    have hpq : p.val=q.val := by
      apply Equiv.ext
      intro a
      obtain ⟨b,rfl⟩ := ((rotateBlocks r).viaEmbedding e).surjective a
      exact Equiv.congr_fun heq b
    exact congrArg (fun y => (r,y)) (Subtype.ext hpq)
  have hcard := Fintype.card_le_of_injective F hF
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, Fintype.card_perm, Fintype.card_fin] at hcard
  exact hcard

/-- Disjoint consecutive triples along the residue chains, omitting an
incomplete layer of triples at the right end of the window. -/
def chainTriples (m k : ℕ) : (Fin (m/(3*k)) × Fin k) × Fin 3 ↪ Fin m :=
  let swap : (Fin (m/(3*k)) × Fin k) × Fin 3 ≃ (Fin (m/(3*k)) × Fin 3) × Fin k :=
    { toFun := fun p => ((p.1.1,p.2),p.1.2)
      invFun := fun p => ((p.1.1,p.2),p.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  swap.toEmbedding.trans
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin k))).toEmbedding.trans
      (finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (by
        rw [Nat.mul_assoc]
        exact Nat.div_mul_le_self m (3*k)))))

theorem chainTriples_val (m k : ℕ) (b : Fin (m/(3*k)) × Fin k) (j : Fin 3) :
    (chainTriples m k (b,j)).val = b.2.val + (3*b.1.val+j.val)*k := by
  change b.2.val+k*(j.val+3*b.1.val) = _
  ring

/-- A permutation gives a total sequence, with a default outside its window. -/
def permutationWindow {m : ℕ} (p : Equiv.Perm (Fin m)) (i : ℕ) : ℕ :=
  if h : i < m then (p ⟨i,h⟩).val else 0

theorem permutationWindow_inside {m : ℕ} (p : Equiv.Perm (Fin m)) (i : Fin m) :
    permutationWindow p i.val = (p i).val := by
  simp [permutationWindow, i.isLt]

theorem permutationWindow_injOn {m : ℕ} (p : Equiv.Perm (Fin m)) :
    Set.InjOn (permutationWindow p) {i | i < m} := by
  intro i hi j hj he
  change i < m at hi
  change j < m at hj
  simp only [permutationWindow, dif_pos hi, dif_pos hj] at he
  exact congrArg Fin.val (p.injective (Fin.ext he))

theorem perm_return_mem_monotoneTriples {m k : ℕ} (hk : 0 < k) (p : Equiv.Perm (Fin m))
    (h : PreservesComparisons (permutationWindow p) m k) :
    p ∈ monotoneTriples (chainTriples m k) := by
  simp only [monotoneTriples, Finset.mem_filter, Finset.mem_univ, true_and]
  intro b
  have comp : ∀ j : Fin 3,
      ((p (chainTriples m k (b,j))).val) = permutationWindow p (b.2.val+(3*b.1.val+j.val)*k) := by
    intro j
    rw [←chainTriples_val]
    exact (permutationWindow_inside p _).symm
  have hi := (chainTriples m k (b,2)).isLt
  rw [chainTriples_val] at hi
  rcases residue_chain_monotone _ hk (permutationWindow_injOn p) h b.2.val with ha | ha
  · left
    change (p (chainTriples m k (b,0))).val < (p (chainTriples m k (b,1))).val ∧
      (p (chainTriples m k (b,1))).val < (p (chainTriples m k (b,2))).val
    rw [comp,comp,comp]
    exact ⟨ha (by omega) (by
      change b.2.val+(3*b.1.val+1)*k < m
      exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) hi),
      ha (by omega) hi⟩
  · right
    change (p (chainTriples m k (b,2))).val < (p (chainTriples m k (b,1))).val ∧
      (p (chainTriples m k (b,1))).val < (p (chainTriples m k (b,0))).val
    rw [comp,comp,comp]
    exact ⟨ha (by omega) hi, ha (by omega) (by
      change b.2.val+(3*b.1.val+1)*k < m
      exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) hi)⟩

/-- If every element of `S` can return in `k` shifts, there are at most
`m! / 3^((m/(3*k))*k)` possible initial states. -/
theorem cardinal_short_returns {m k : ℕ} (hk : 0 < k)
    (S : Finset (Equiv.Perm (Fin m)))
    (h : ∀ p ∈ S, PreservesComparisons (permutationWindow p) m k) :
    3^((m/(3*k))*k) * S.card ≤ m.factorial := by
  have hsub : S ⊆ monotoneTriples (chainTriples m k) :=
    fun p hp => perm_return_mem_monotoneTriples hk p (h p hp)
  apply le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))
  simpa using card_monotone_triples (chainTriples m k)

/-- The number of returnable initial states is exponentially smaller than the
number of permutations, uniformly for `1 ≤ k ≤ m/3`. -/
theorem cardinal_short_returns_uniform {m k : ℕ} (hk : 0 < k) (hkm : 3*k ≤ m)
    (S : Finset (Equiv.Perm (Fin m)))
    (h : ∀ p ∈ S, PreservesComparisons (permutationWindow p) m k) :
    3^(m/6) * S.card ≤ m.factorial := by
  have hq : 1 ≤ m/(3*k) := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hkm)
  have hr := Nat.mod_lt m (show 0 < 3*k by omega)
  have hd := Nat.mod_add_div m (3*k)
  have hle := Nat.mul_le_mul_right (3*k) hq
  have hb : m ≤ (m/(3*k))*k*6 := by nlinarith only [hd, hr, hle]
  have hpow : m/6 ≤ (m/(3*k))*k := by
    simpa using Nat.div_le_div_right (c := 6) hb
  exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hpow))
    (cardinal_short_returns hk S h)

end Overlap

#print axioms Overlap.residue_chain_monotone
#print axioms Overlap.closed_walk_preserves
#print axioms Overlap.card_monotone_triples
#print axioms Overlap.cardinal_short_returns
#print axioms Overlap.cardinal_short_returns_uniform
