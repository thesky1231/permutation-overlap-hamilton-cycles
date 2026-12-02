import Overlap.Graph

namespace Overlap

/-- Standardize a tuple of distinct natural labels by sorting its image. -/
private noncomputable def ranks {l : ℕ} (u : Fin l → ℕ) (hu : Function.Injective u) :
    Pattern l := by
  classical
  let s := Finset.univ.image u
  have hs : s.card = l := by simp [s,Finset.card_image_of_injective _ hu]
  let f : Fin l → s := fun i => ⟨u i,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro i j h
      exact hu (congrArg Subtype.val h)
    · intro z
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp z.property
      exact ⟨i,Subtype.ext hi⟩
  exact (Equiv.ofBijective f hbij).trans (s.orderIsoOfFin hs).symm.toEquiv

private theorem ranks_lt {l : ℕ} (u : Fin l → ℕ) (hu : Function.Injective u)
    (i j : Fin l) : ranks u hu i < ranks u hu j ↔ u i < u j := by
  classical
  unfold ranks
  exact OrderIso.lt_iff_lt _

private def offset {n l : ℕ} (t : ℕ) (h : t+l ≤ n) (i : Fin l) : Fin n :=
  ⟨t+i.val,by have := i.isLt; omega⟩

private theorem offset_injective {n l : ℕ} (t : ℕ) (h : t+l ≤ n) :
    Function.Injective (offset t h) := by
  intro i j hij
  apply Fin.ext
  have h' := congrArg Fin.val hij
  exact Nat.add_left_cancel h'

private noncomputable def window {n l : ℕ} (w : Pattern n) (t : ℕ) (h : t+l ≤ n) : Pattern l :=
  ranks (fun i => (w (offset t h i)).val)
    (Fin.val_injective.comp (w.injective.comp (offset_injective t h)))

private theorem window_lt {n l : ℕ} (w : Pattern n) (t : ℕ) (h : t+l ≤ n)
    (i j : Fin l) : window w t h i < window w t h j ↔ w (offset t h i) < w (offset t h j) :=
  ranks_lt _ _ _ _

private def joined {m : ℕ} (p q : Pattern m) : Pattern (m+m) :=
  finSumFinEquiv.symm.trans ((p.sumCongr q).trans finSumFinEquiv)

private theorem joined_left {m : ℕ} (p q : Pattern m) (i : Fin m) :
    joined p q (i.castAdd m) = (p i).castAdd m := by simp [joined]

private theorem joined_right {m : ℕ} (p q : Pattern m) (i : Fin m) :
    joined p q (Fin.natAdd m i) = Fin.natAdd m (q i) := by
  simp only [joined,Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd,Equiv.sumCongr_apply,
    Sum.map_inr,finSumFinEquiv_apply_right]

/-- From any pattern to any other, there is a walk of exactly m shifts.
Each edge is an actual length-(m+1) pattern, so parallel arcs retain their labels. -/
theorem exists_walk_length_m {m : ℕ} (p q : Pattern m) :
    ∃ (v : Fin (m+1) → Pattern m) (e : Fin m → Pattern (m+1)),
      v 0 = p ∧ v (Fin.last m) = q ∧
      ∀ t : Fin m, prefixPattern (e t) = v t.castSucc ∧ suffixPattern (e t) = v t.succ := by
  let w := joined p q
  let v (t : Fin (m+1)) := window w t.val (by have := t.isLt; omega : t.val+m ≤ m+m)
  let e (t : Fin m) := window w t.val (by have := t.isLt; omega : t.val+(m+1) ≤ m+m)
  refine ⟨v,e,?_,?_,?_⟩
  · apply pattern_ext
    intro i j
    rw [show v 0 = window w 0 (by omega : 0+m ≤ m+m) from rfl,window_lt]
    have he (a : Fin m) : offset 0 (by omega : 0+m ≤ m+m) a = a.castAdd m := by
      apply Fin.ext
      simp [offset]
    rw [he,he]
    simp only [w,joined_left]
    rfl
  · apply pattern_ext
    intro i j
    rw [show v (Fin.last m) = window w m (by omega : m+m ≤ m+m) from rfl,window_lt]
    have he (a : Fin m) : offset m (by omega : m+m ≤ m+m) a = Fin.natAdd m a := rfl
    rw [he,he]
    simp only [w,joined_right]
    change m+(q i).val < m+(q j).val ↔ (q i).val < (q j).val
    omega
  · intro t
    constructor
    · apply pattern_ext
      intro i j
      simp only [prefixPattern,erase_lt_iff,Fin.succAbove_last,e,v,window_lt]
      rfl
    · apply pattern_ext
      intro i j
      simp only [suffixPattern,erase_lt_iff,Fin.succAbove_zero,e,v,window_lt]
      have he (a : Fin m) :
          offset t.val (by have := t.isLt; omega : t.val+(m+1) ≤ m+m) a.succ =
          offset t.succ.val (by have := t.isLt; simp : t.succ.val+m ≤ m+m) a := by
        apply Fin.ext
        simp [offset, Nat.add_comm, Nat.add_left_comm]
      rw [he,he]

/-- The two endpoints do not identify parallel arcs. Each longer pattern is counted. -/
noncomputable def arcMultiplicity {m : ℕ} (p q : Pattern m) : ℕ :=
  Nat.card {a : Pattern (m+1) // prefixPattern a = p ∧ suffixPattern a = q}

/-- Uniform choice of one of the m+1 outgoing labelled arcs. -/
noncomputable def transitionMatrix (m : ℕ) : Matrix (Pattern m) (Pattern m) ℝ :=
  fun p q => (arcMultiplicity p q : ℝ) / ((m : ℝ)+1)

theorem transition_nonneg {m : ℕ} (p q : Pattern m) : 0 ≤ transitionMatrix m p q :=
  div_nonneg (Nat.cast_nonneg _) (by positivity)

theorem transition_pow_nonneg {m : ℕ} (k : ℕ) (p q : Pattern m) :
    0 ≤ (transitionMatrix m ^ k) p q := by
  classical
  induction k generalizing p q with
  | zero => by_cases h : p=q <;> simp [h]
  | succ k ih =>
    rw [pow_succ,Matrix.mul_apply]
    exact Finset.sum_nonneg fun t _ => mul_nonneg (ih p t) (transition_nonneg t q)

private theorem transition_of_arc {m : ℕ} {p q : Pattern m} (a : Pattern (m+1))
    (hp : prefixPattern a = p) (hq : suffixPattern a = q) :
    1 / ((m : ℝ)+1) ≤ transitionMatrix m p q := by
  have : Nonempty {e : Pattern (m+1) // prefixPattern e = p ∧ suffixPattern e = q} :=
    ⟨⟨a,hp,hq⟩⟩
  have h : 1 ≤ arcMultiplicity p q := Nat.card_pos
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

/-- Every m-step probability is at least the probability of the one constructed walk. -/
theorem transition_pow_m_lower {m : ℕ} (p q : Pattern m) :
    (1 / ((m : ℝ)+1))^m ≤ (transitionMatrix m ^ m) p q := by
  classical
  obtain ⟨v,e,hs,ht,edges⟩ := exists_walk_length_m p q
  have along (j : ℕ) (hj : j ≤ m) :
      (1 / ((m : ℝ)+1))^j ≤ (transitionMatrix m ^ j) p (v ⟨j,by omega⟩) := by
    induction j with
    | zero =>
      change (1 / ((m : ℝ)+1))^0 ≤ (transitionMatrix m ^ 0) p (v 0)
      rw [hs]
      simp
    | succ j ih =>
      let t : Fin m := ⟨j,by omega⟩
      have here : (1 / ((m : ℝ)+1))^j ≤ (transitionMatrix m ^ j) p (v t.castSucc) :=
        ih (by omega)
      have step := transition_of_arc (e t) (edges t).1 (edges t).2
      change (1 / ((m : ℝ)+1))^(j+1) ≤ (transitionMatrix m ^ (j+1)) p (v t.succ)
      rw [pow_succ,pow_succ,Matrix.mul_apply]
      exact (mul_le_mul here step (by positivity) (transition_pow_nonneg j p _)).trans
        (Finset.single_le_sum (fun x _ => mul_nonneg (transition_pow_nonneg j p x)
          (transition_nonneg x (v t.succ))) (Finset.mem_univ (v t.castSucc)))
  have h : (1 / ((m : ℝ)+1))^m ≤ (transitionMatrix m ^ m) p (v (Fin.last m)) :=
    along m le_rfl
  simpa only [ht] using h

end Overlap
