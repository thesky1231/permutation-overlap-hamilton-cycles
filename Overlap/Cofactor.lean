import Overlap.MatrixTree
import Overlap.Spread

namespace Overlap

open Finset

abbrev Nonroot {m : ℕ} (r : Pattern m) := {p : Pattern m // p≠r}
abbrev Leaving {m : ℕ} {r : Pattern m} (i : Nonroot r) :=
  {a : Pattern (m+1) // prefixPattern a=i.val}

private def rootOption {m : ℕ} (r p : Pattern m) : Option (Nonroot r) :=
  if h : p=r then none else some ⟨p,h⟩

private theorem rootOption_some {m : ℕ} {r p : Pattern m} (j : Nonroot r) :
    rootOption r p=some j ↔ p=j.val := by
  unfold rootOption
  split
  · rename_i h; subst p; simp [Ne.symm j.property]
  · simp [Subtype.ext_iff]

def edgeTarget {m : ℕ} {r : Pattern m} (i : Nonroot r) (a : Leaving i) :
    Option (Nonroot r) := rootOption r (suffixPattern a.val)

/-- Count last-exit choices reaching the given root, distinguishing parallel arcs. -/
noncomputable def treeCount {m : ℕ} (r : Pattern m) : ℕ :=
  Nat.card {f : ∀ i : Nonroot r, Leaving i // Tree.Rooted (fun i => edgeTarget i (f i))}

private def fiberPair {m : ℕ} {r : Pattern m} (i j : Nonroot r) :
    {a : Leaving i // edgeTarget i a = some j} ≃
      {a : Pattern (m+1) // prefixPattern a=i.val ∧ suffixPattern a=j.val} where
  toFun a := ⟨a.val.val,a.val.property,(rootOption_some j).mp a.property⟩
  invFun a := ⟨⟨a.val,a.property.1⟩,(rootOption_some j).mpr a.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The graph's reduced Laplacian, in the row convention used by the walk. -/
noncomputable def laplacianMinor {m : ℕ} (r : Pattern m) : Matrix (Nonroot r) (Nonroot r) ℚ :=
  fun i j => (if i=j then (m:ℚ)+1 else 0) - arcMultiplicity i.val j.val

theorem laplacian_tree_count {m : ℕ} (r : Pattern m) :
    (laplacianMinor r).det = (treeCount r:ℚ) := by
  classical
  have he : laplacianMinor r = Tree.minor (fun i : Nonroot r => Leaving i) edgeTarget := by
    ext i j
    simp only [laplacianMinor,Tree.minor,sum_sub_distrib]
    congr 1
    · have h : Fintype.card (Leaving i)=m+1 := by
        rw [←Nat.card_eq_fintype_card]
        exact degree (Fin.last m) i.val
      by_cases eq : i=j
      · subst j; simp [h]
      · simp [eq]
    · have card := Nat.card_congr (fiberPair i j)
      change Nat.card {a : Leaving i // edgeTarget i a = some j} = arcMultiplicity i.val j.val at card
      rw [←card,Nat.card_eq_fintype_card,Fintype.card_subtype]
      simp
  rw [he,Tree.directed_matrix_tree]
  rfl

end Overlap
#print axioms Overlap.laplacian_tree_count
