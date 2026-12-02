import Mathlib

namespace Overlap.Tree

open Matrix Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- none denotes the distinguished root, which is absent from the principal minor. -/
def walk (f : V → Option V) : ℕ → V → Option V
  | 0, i => some i
  | k+1, i => (f i).bind (walk f k)

def Reaches (f : V → Option V) (i : V) : Prop := ∃ k, walk f k i=none
def Rooted (f : V → Option V) : Prop := ∀ i, Reaches f i

def stepMatrix (f : V → Option V) : Matrix V V ℚ :=
  fun i j => if f i=some j then 1 else 0

omit [Fintype V] [DecidableEq V] in
private theorem walk_comp (f : V → Option V) (a b : ℕ) (i : V) :
    walk f (a+b) i=(walk f a i).bind (walk f b) := by
  induction a generalizing i with
  | zero => simp [walk]
  | succ a ih =>
    rw [Nat.succ_add,walk,walk]
    cases e : f i with
    | none => rfl
    | some j => simpa using ih j

omit [Fintype V] [DecidableEq V] in
private theorem walk_stays (f : V → Option V) {i : V} {a b : ℕ} (h : walk f a i=none)
    (hab : a≤b) : walk f b i=none := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [walk_comp,h]; rfl

theorem power (f : V → Option V) (k : ℕ) :
    (stepMatrix f)^k = stepMatrix (walk f k) := by
  induction k with
  | zero => ext i j; simp [stepMatrix,walk,Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ',ih]; ext i j
    rw [Matrix.mul_apply]
    cases e : f i with
    | none => simp [stepMatrix,walk,e]
    | some x =>
      rw [Finset.sum_eq_single x]
      · simp [stepMatrix,e,walk]
      · intro y _ hy; simp [stepMatrix,e,Ne.symm hy]
      · simp

private theorem rooted_nilpotent (f : V → Option V) (h : Rooted f) : IsNilpotent (stepMatrix f) := by
  choose t ht using h
  let b := ∑ i, t i
  refine ⟨b,?_⟩
  rw [power]; ext i j
  have he := walk_stays f (ht i) (show t i≤b from Finset.single_le_sum (fun i _ => Nat.zero_le (t i)) (mem_univ i))
  simp [stepMatrix,he]

omit [Fintype V] [DecidableEq V] in
private theorem reaches_step (f : V → Option V) {i j : V} (e : f i=some j) :
    Reaches f i ↔ Reaches f j := by
  constructor
  · rintro ⟨k,hk⟩; cases k with
    | zero => simp [walk] at hk
    | succ k => exact ⟨k,by simpa [walk,e] using hk⟩
  · rintro ⟨k,hk⟩; exact ⟨k+1,by simpa [walk,e] using hk⟩

/-- Each choice of one outgoing arc per nonroot contributes one precisely for a tree. -/
theorem det_functional (f : V → Option V) :
    (1-stepMatrix f).det = (@ite ℚ (Rooted f) (Classical.propDecidable _) 1 0) := by
  classical
  by_cases ht : Rooted f
  · rw [if_pos ht]
    have hp := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent (rooted_nilpotent f ht)
    have hz := sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp hp)
    have he := congrArg (Polynomial.eval (1:ℚ)) hz
    simpa [Matrix.eval_charpoly] using he
  · rw [if_neg ht]
    let v : V → ℚ := fun i => if Reaches f i then 0 else 1
    have hv : v≠0 := by
      intro hz; apply ht; intro i; by_contra h
      have hi := congrFun hz i; simp [v,h] at hi
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨v,hv,?_⟩
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero]
    funext i; rw [Matrix.mulVec,dotProduct]
    cases e : f i with
    | none =>
      have h : Reaches f i := ⟨1,by simp [walk,e]⟩
      simp [v,h,stepMatrix,e]
    | some j =>
      rw [Finset.sum_eq_single j]
      · simp [v,stepMatrix,e,reaches_step f e]
      · intro y _ hy; simp [stepMatrix,e,Ne.symm hy]
      · simp

variable (E : V → Type*) [∀ i, Fintype (E i)]
/-- Principal row Laplacian, with parallel arcs supplied as distinct elements of E i. -/
def minor (dest : ∀ i, E i → Option V) : Matrix V V ℚ :=
  fun i j => ∑ e : E i, ((if i=j then 1 else 0) - (if dest i e=some j then 1 else 0))

/-- Directed matrix-tree formula for a finite multigraph with a distinguished root.
A last exit is an arc choice, so parallel arcs are counted separately. -/
theorem directed_matrix_tree (dest : ∀ i, E i → Option V) :
    (minor E dest).det = (Nat.card {f : ∀ i, E i // Rooted (fun i => dest i (f i))} : ℚ) := by
  classical
  let rows (i : V) (e : E i) : V → ℚ :=
    fun j => (if i=j then 1 else 0) - (if dest i e=some j then 1 else 0)
  have expand := (Matrix.detRowAlternating (R:=ℚ) (n:=V)).toMultilinearMap.map_sum rows
  have left : (fun i => ∑ e : E i, rows i e) = minor E dest := by
    funext i j; simp [minor,rows,Finset.sum_apply]
  have right (f : ∀ i, E i) :
      (fun i => rows i (f i)) = (1 : Matrix V V ℚ)-stepMatrix (fun i => dest i (f i)) := by
    funext i j; simp [rows,stepMatrix,Matrix.one_apply]
  change Matrix.detRowAlternating _=_
  rw [←left]
  change ((Matrix.detRowAlternating (R:=ℚ) (n:=V)).toMultilinearMap _) = _
  rw [expand]
  simp_rw [right]
  change ∑ f : ∀ i, E i, (1-stepMatrix (fun i => dest i (f i))).det = _
  simp only [det_functional]
  simp [Nat.card_eq_fintype_card,Fintype.card_subtype]

end Overlap.Tree
#print axioms Overlap.Tree.directed_matrix_tree
