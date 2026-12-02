import Mathlib

namespace Overlap

abbrev Pattern (n : ℕ) := Equiv.Perm (Fin n)

theorem card_patterns (n : ℕ) : Fintype.card (Pattern n) = n.factorial := by simp [Pattern,Fintype.card_perm]

/-- Remove position d from a permutation and rerank the remaining values. -/
def erasePos {m : ℕ} (d : Fin (m+1)) (p : Pattern (m+1)) : Pattern m :=
  (finSuccAboveEquiv d).trans ((p.subtypeEquiv (p := fun i => i ≠ d) (q := fun v => v ≠ p d)
    (by intro i; simp)).trans (finSuccAboveEquiv (p d)).symm)

theorem erase_spec {m : ℕ} (d : Fin (m+1)) (p : Pattern (m+1)) (i : Fin m) :
    (p d).succAbove (erasePos d p i) = p (d.succAbove i) := by
  change ((finSuccAboveEquiv (p d)) ((finSuccAboveEquiv (p d)).symm _) : Fin (m+1)) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- Insert a distinguished value of rank r at position d. -/
def insertPos {m : ℕ} (d r : Fin (m+1)) (q : Pattern m) : Pattern (m+1) :=
  (finSuccEquiv' d).trans (q.optionCongr.trans (finSuccEquiv' r).symm)

@[simp] theorem insert_at {m : ℕ} (d r : Fin (m+1)) (q : Pattern m) : insertPos d r q d = r := by
  simp [insertPos]

theorem insert_away {m : ℕ} (d r : Fin (m+1)) (q : Pattern m) (i : Fin m) :
    insertPos d r q (d.succAbove i) = r.succAbove (q i) := by simp [insertPos]

@[simp] theorem erase_insert {m : ℕ} (d r : Fin (m+1)) (q : Pattern m) :
    erasePos d (insertPos d r q) = q := by
  apply Equiv.ext
  intro i
  apply (r.succAboveOrderEmb.injective)
  change r.succAbove _ = r.succAbove _
  simpa only [insert_at,insert_away] using erase_spec d (insertPos d r q) i

@[simp] theorem insert_erase {m : ℕ} (d : Fin (m+1)) (p : Pattern (m+1)) :
    insertPos d (p d) (erasePos d p) = p := by
  ext j
  by_cases he : j=d
  · subst j; simp
  · obtain ⟨i,hi⟩ := (finSuccAboveEquiv d).surjective ⟨j,he⟩
    have e : d.succAbove i=j := congrArg Subtype.val hi
    rw [←e,insert_away,erase_spec]

/-- An arc with a prescribed endpoint is specified by its omitted rank. -/
def endpointFiber {m : ℕ} (d : Fin (m+1)) (q : Pattern m) :
    {p : Pattern (m+1) // erasePos d p=q} ≃ Fin (m+1) where
  toFun p := p.val d
  invFun r := ⟨insertPos d r q,erase_insert ..⟩
  left_inv := by
    rintro ⟨p,rfl⟩
    exact Subtype.ext (insert_erase d p)
  right_inv r := insert_at ..

theorem degree {m : ℕ} (d : Fin (m+1)) (q : Pattern m) :
    Nat.card {p : Pattern (m+1) // erasePos d p=q} = m+1 := by
  rw [Nat.card_congr (endpointFiber d q),Nat.card_fin]

/-- Each pattern of length m+1 labels one arc from its prefix to its suffix. -/
def prefixPattern {m : ℕ} : Pattern (m+1) → Pattern m := erasePos (Fin.last m)
def suffixPattern {m : ℕ} : Pattern (m+1) → Pattern m := erasePos 0

def Adjoins {m : ℕ} (p q : Pattern (m+1)) : Prop := suffixPattern p=prefixPattern q

/-- The graph in Feldman's question uses the relative order of the overlapping positions. -/
def ComparisonsAgree {m : ℕ} (p q : Pattern (m+1)) : Prop :=
  ∀ i j : Fin m, p i.succ < p j.succ ↔ q i.castSucc < q j.castSucc

theorem erase_lt_iff {m : ℕ} (d : Fin (m+1)) (p : Pattern (m+1)) (i j : Fin m) :
    erasePos d p i < erasePos d p j ↔ p (d.succAbove i) < p (d.succAbove j) := by
  rw [←erase_spec d p i,←erase_spec d p j]
  exact (p d).succAboveOrderEmb.lt_iff_lt.symm

theorem pattern_ext {m : ℕ} (p q : Pattern m)
    (h : ∀ i j, p i < p j ↔ q i < q j) : p=q := by
  have hm : StrictMono (fun a => q (p.symm a)) := by
    intro a b hab; apply (h _ _).mp; simpa using hab
  have he := hm.eq_id
  apply Equiv.ext
  intro i
  simpa using (congrFun he (p i)).symm

theorem adjoins_iff {m : ℕ} (p q : Pattern (m+1)) : Adjoins p q ↔ ComparisonsAgree p q := by
  have l (i j : Fin m) : suffixPattern p i < suffixPattern p j ↔ p i.succ < p j.succ := by
    simpa only [suffixPattern, Fin.succAbove_zero] using erase_lt_iff 0 p i j
  have r (i j : Fin m) : prefixPattern q i < prefixPattern q j ↔ q i.castSucc < q j.castSucc := by
    simpa only [prefixPattern, Fin.succAbove_last] using erase_lt_iff (Fin.last m) q i j
  constructor
  · intro h i j; change suffixPattern p=prefixPattern q at h
    rw [←l,←r,h]
  · intro h
    exact pattern_ext _ _ (fun i j => (l i j).trans ((h i j).trans (r i j).symm))

/-- Label the n! positions in a directed tour, fixing position zero at the identity permutation. -/
def nextPosition {N : ℕ} (i : Fin N) : Fin N :=
  ⟨(i.val+1)%N, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

noncomputable def HamiltonianCount (m : ℕ) : ℕ :=
  Nat.card {tour : Fin ((m+1).factorial) ≃ Pattern (m+1) //
    tour ⟨0,Nat.factorial_pos _⟩ = Equiv.refl _ ∧
    ∀ i, ComparisonsAgree (tour i) (tour (nextPosition i))}

/-- Target from the research note, indexed by m=n-1. -/
def LogEstimate : Prop :=
  Asymptotics.IsBigO Filter.atTop
    (fun m : ℕ => Real.log (HamiltonianCount m : ℝ) -
      ((m.factorial : ℝ)-1)*Real.log ((m+1).factorial : ℝ))
    (fun m : ℕ => (m.factorial:ℝ)*(3:ℝ)^(-(m:ℝ)/3)*Real.log (m+1))

end Overlap
