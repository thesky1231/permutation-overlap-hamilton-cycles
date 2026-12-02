import Overlap.Graph

namespace Overlap

/-- A tour of the overlap multigraph uses each labelled arc once. The selected
starting label fixes a representative of the cyclic tour. -/
def EulerTour (m : ℕ) (a : Pattern (m+1)) :=
  {tour : Fin ((m+1).factorial) ≃ Pattern (m+1) //
    tour ⟨0,Nat.factorial_pos _⟩ = a ∧
      ∀ i, Adjoins (tour i) (tour (nextPosition i))}

/-- The line-digraph Hamiltonian representation and the labelled Eulerian
representation use the same ordered label list. -/
def hamiltonianEulerEquiv (m : ℕ) :
    {tour : Fin ((m+1).factorial) ≃ Pattern (m+1) //
      tour ⟨0,Nat.factorial_pos _⟩ = Equiv.refl _ ∧
      ∀ i, ComparisonsAgree (tour i) (tour (nextPosition i))} ≃
    EulerTour m (Equiv.refl _) where
  toFun t := ⟨t.val, t.property.1, fun i => (adjoins_iff ..).mpr (t.property.2 i)⟩
  invFun t := ⟨t.val, t.property.1, fun i => (adjoins_iff ..).mp (t.property.2 i)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

theorem count_euler_identity (m : ℕ) :
    HamiltonianCount m = Nat.card (EulerTour m (Equiv.refl _)) :=
  Nat.card_congr (hamiltonianEulerEquiv m)

private theorem nextPosition_eq_add {n : ℕ} [NeZero n] (i : Fin n) :
    nextPosition i = i+1 := by
  apply Fin.ext
  simp [nextPosition,Fin.add_def,Nat.add_mod_mod]

private def rebaseEuler {m : ℕ} {a : Pattern (m+1)} (b : Pattern (m+1))
    (u : EulerTour m a) : EulerTour m b := by
  letI : NeZero ((m+1).factorial) := ⟨Nat.ne_of_gt (Nat.factorial_pos _)⟩
  let t := u.val.symm b
  refine ⟨(Equiv.addRight t).trans u.val, ?_, ?_⟩
  · change u.val ((0:Fin _) + t) = b
    rw [zero_add]
    exact u.val.apply_symm_apply b
  · intro i
    have h : nextPosition i + t = nextPosition (i+t) := by
      rw [nextPosition_eq_add,nextPosition_eq_add]
      abel
    change Adjoins (u.val (i+t)) (u.val (nextPosition i+t))
    rw [h]
    exact u.property.2 (i+t)

private theorem rebaseEuler_rebaseEuler {m : ℕ} {a b : Pattern (m+1)}
    (u : EulerTour m a) : rebaseEuler a (rebaseEuler b u) = u := by
  let _ : NeZero ((m+1).factorial) := ⟨Nat.ne_of_gt (Nat.factorial_pos _)⟩
  let t := u.val.symm b
  have hi : (rebaseEuler b u).val.symm a = -t := by
    apply (rebaseEuler b u).val.symm_apply_eq.mpr
    change a = u.val (-t+t)
    rw [neg_add_cancel]
    exact u.property.1.symm
  apply Subtype.ext
  apply Equiv.ext
  intro i
  change u.val ((i+(rebaseEuler b u).val.symm a)+t) = u.val i
  rw [hi,add_assoc,neg_add_cancel,add_zero]

/-- Rotation to the unique position of the desired labelled arc is invertible. -/
def eulerStartingArcEquiv {m : ℕ} (a b : Pattern (m+1)) : EulerTour m a ≃ EulerTour m b where
  toFun := rebaseEuler b
  invFun := rebaseEuler a
  left_inv := rebaseEuler_rebaseEuler
  right_inv := rebaseEuler_rebaseEuler

theorem count_euler_starting_arc {m : ℕ} (a : Pattern (m+1)) :
    HamiltonianCount m = Nat.card (EulerTour m a) :=
  (count_euler_identity m).trans (Nat.card_congr (eulerStartingArcEquiv (Equiv.refl _) a))

end Overlap

#print axioms Overlap.count_euler_starting_arc
