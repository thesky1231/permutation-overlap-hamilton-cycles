import Overlap.EulerTours
import Overlap.Cofactor

namespace Overlap
namespace Best

open Finset

variable {m : ℕ} {a : Pattern (m+1)}

private def departureTimes (u : EulerTour m a) (v : Pattern m) :
    Finset (Fin ((m+1).factorial)) :=
  univ.filter (fun i => prefixPattern (u.val i) = v)

private theorem departureTimes_nonempty (u : EulerTour m a) (v : Pattern m) :
    (departureTimes u v).Nonempty := by
  let edge := insertPos (Fin.last m) 0 v
  refine ⟨u.val.symm edge, mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  simp [edge,prefixPattern]

/-- The position of the last departure from a vertex in the linear list. -/
def lastTime (u : EulerTour m a) (v : Pattern m) : Fin ((m+1).factorial) :=
  (departureTimes u v).max' (departureTimes_nonempty u v)

theorem lastTime_source (u : EulerTour m a) (v : Pattern m) :
    prefixPattern (u.val (lastTime u v)) = v := by
  have hh : lastTime u v ∈ departureTimes u v := Finset.max'_mem _ _
  exact (mem_filter.mp hh).2

private theorem le_lastTime (u : EulerTour m a) {v : Pattern m}
    {i : Fin ((m+1).factorial)} (hi : prefixPattern (u.val i) = v) :
    i ≤ lastTime u v := by
  have hh : i ∈ departureTimes u v := mem_filter.mpr ⟨mem_univ _,hi⟩
  exact Finset.le_max' _ _ hh

/-- The arc leaving a vertex last retains its full label. -/
def lastArc (u : EulerTour m a) (v : Pattern m) : Pattern (m+1) :=
  u.val (lastTime u v)

theorem lastArc_source (u : EulerTour m a) (v : Pattern m) :
    prefixPattern (lastArc u v) = v := lastTime_source u v

private theorem nextPosition_increases_of_ne_zero {N : ℕ} (i : Fin N)
    (h : (nextPosition i).val ≠ 0) : i < nextPosition i := by
  change i.val < (i.val+1)%N
  have hi := i.isLt
  have hn : i.val+1 < N := by
    by_contra! he
    have ee : i.val+1=N := by omega
    exact h (by simp [nextPosition,ee])
  rw [Nat.mod_eq_of_lt hn]
  omega

/-- A last departure to a nonroot vertex strictly advances the last-exit time. -/
theorem lastTime_lt_of_target_ne_root (u : EulerTour m a) (v : Pattern m)
    (hn : suffixPattern (lastArc u v) ≠ prefixPattern a) :
    lastTime u v < lastTime u (suffixPattern (lastArc u v)) := by
  let i := lastTime u v
  have hs : suffixPattern (u.val i) = prefixPattern (u.val (nextPosition i)) :=
    u.property.2 i
  have hnext : (nextPosition i).val ≠ 0 := by
    intro he
    have heq : nextPosition i = ⟨0,Nat.factorial_pos _⟩ := Fin.ext he
    rw [heq,u.property.1] at hs
    exact hn hs
  exact (nextPosition_increases_of_ne_zero i hnext).trans_le (le_lastTime u hs.symm)

/-- The root has no tree successor, and entering the root ends iteration. -/
def lastExitNext (u : EulerTour m a) (v : {v : Pattern m // v ≠ prefixPattern a}) :
    Option {v : Pattern m // v ≠ prefixPattern a} :=
  if h : suffixPattern (lastArc u v.val) = prefixPattern a then none
  else some ⟨suffixPattern (lastArc u v.val),h⟩

/-- The nonroot last exits of a labelled Euler tour form a rooted functional tree. -/
theorem lastExit_rooted (u : EulerTour m a) : Tree.Rooted (lastExitNext u) := by
  intro v
  let rank : {v : Pattern m // v ≠ prefixPattern a} → ℕ :=
    fun x => (m+1).factorial-(lastTime u x.val).val
  have terminate (b : ℕ) (x : {v : Pattern m // v ≠ prefixPattern a}) (hx : rank x = b) :
      Tree.Reaches (lastExitNext u) x := by
    induction b using Nat.strong_induction_on generalizing x with
    | h b ih =>
      by_cases he : suffixPattern (lastArc u x.val) = prefixPattern a
      · exact ⟨1,by simp [Tree.walk,lastExitNext,he]⟩
      · let y : {v : Pattern m // v ≠ prefixPattern a} :=
          ⟨suffixPattern (lastArc u x.val),he⟩
        have ht : (lastTime u x.val).val < (lastTime u y.val).val :=
          lastTime_lt_of_target_ne_root u x.val he
        have hf := (lastTime u y.val).isLt
        have hr : rank y < b := by
          rw [←hx]
          dsimp [rank]
          omega
        obtain ⟨k,hk⟩ := ih (rank y) hr y rfl
        exact ⟨k+1,by simpa [Tree.walk,lastExitNext,he,y] using hk⟩
  exact terminate (rank v) v rfl

/-- A local order lists each outgoing arc once, retaining its label. -/
abbrev LocalOrder (v : Pattern m) :=
    Fin (m+1) ≃ {a : Pattern (m+1) // prefixPattern a = v}

private def timesToArcs (u : EulerTour m a) (v : Pattern m) :
    departureTimes u v ≃ {a : Pattern (m+1) // prefixPattern a = v} where
  toFun i := ⟨u.val i.val,(mem_filter.mp i.property).2⟩
  invFun e := ⟨u.val.symm e.val,mem_filter.mpr ⟨mem_univ _,by simp [e.property]⟩⟩
  left_inv i := Subtype.ext (u.val.symm_apply_apply i.val)
  right_inv e := Subtype.ext (u.val.apply_symm_apply e.val)

private theorem departureTimes_card (u : EulerTour m a) (v : Pattern m) :
    (departureTimes u v).card = m+1 := by
  rw [←Fintype.card_coe,Fintype.card_congr (timesToArcs u v),←Nat.card_eq_fintype_card]
  exact degree (Fin.last m) v

private noncomputable def localTimeOrder (u : EulerTour m a) (v : Pattern m) :
    Fin (m+1) ≃o departureTimes u v :=
  (departureTimes u v).orderIsoOfFin (departureTimes_card u v)

/-- Sort the departing positions in the tour to extract its local orders. -/
noncomputable def extractOrder (u : EulerTour m a) (v : Pattern m) : LocalOrder v :=
  (localTimeOrder u v).toEquiv.trans (timesToArcs u v)

theorem extractOrder_root_first (u : EulerTour m a) :
    ((extractOrder u (prefixPattern a)) 0).val = a := by
  let i : Fin ((m+1).factorial) := ⟨0,Nat.factorial_pos _⟩
  have hi : i ∈ departureTimes u (prefixPattern a) := by
    apply mem_filter.mpr
    exact ⟨mem_univ _,congrArg prefixPattern u.property.1⟩
  let e := localTimeOrder u (prefixPattern a)
  have hb : e 0 ≤ ⟨i,hi⟩ := by
    have h : (0:Fin (m+1)) ≤ e.symm ⟨i,hi⟩ := Fin.zero_le _
    simpa only [OrderIso.apply_symm_apply] using e.monotone h
  have h0 : (e 0).val = i := by
    exact le_antisymm (show (e 0).val ≤ i from hb) (Nat.zero_le _)
  change u.val (e 0).val = a
  rw [h0]
  exact u.property.1

theorem extractOrder_last (u : EulerTour m a) (v : Pattern m) :
    ((extractOrder u v) (Fin.last m)).val = lastArc u v := by
  have hi : lastTime u v ∈ departureTimes u v :=
    mem_filter.mpr ⟨mem_univ _,lastTime_source u v⟩
  let e := localTimeOrder u v
  have h1 : ⟨lastTime u v,hi⟩ ≤ e (Fin.last m) := by
    have h : e.symm ⟨lastTime u v,hi⟩ ≤ Fin.last m := Fin.le_last _
    simpa only [OrderIso.apply_symm_apply] using e.monotone h
  have h2 : (e (Fin.last m)).val ≤ lastTime u v :=
    le_lastTime u (mem_filter.mp (e (Fin.last m)).property).2
  change u.val (e (Fin.last m)).val = u.val (lastTime u v)
  rw [le_antisymm h2 h1]

/-- Fixing one specified arc in one specified slot leaves exactly m! local
orders. This includes both the root's fixed first slot and each tree slot. -/
theorem count_local_order_fixed (v : Pattern m) (d : Fin (m+1))
    (a : {a : Pattern (m+1) // prefixPattern a=v}) :
    Nat.card {o : LocalOrder v // o d = a} = m.factorial := by
  let f : {a : Pattern (m+1) // prefixPattern a=v} ≃ Fin (m+1) := endpointFiber (Fin.last m) v
  let e : {o : LocalOrder v // o d=a} ≃ {p : Pattern (m+1) // p d=f a} :=
    { toFun := fun o => ⟨o.val.trans f,congrArg f o.property⟩
      invFun := fun p => ⟨p.val.trans f.symm,by
        change f.symm (p.val d)=a
        rw [p.property,f.symm_apply_apply]⟩
      left_inv := fun o => Subtype.ext (Equiv.ext (fun i => f.symm_apply_apply (o.val i)))
      right_inv := fun p => Subtype.ext (Equiv.ext (fun i => f.apply_symm_apply (p.val i))) }
  let e' : {p : Pattern (m+1) // p d=f a} ≃ Pattern m :=
    { toFun := fun p => erasePos d p.val
      invFun := fun p => ⟨insertPos d (f a) p,insert_at ..⟩
      left_inv := fun p => Subtype.ext (by
        change insertPos d (f a) (erasePos d p.val) = p.val
        exact (congrArg (fun b => insertPos d b (erasePos d p.val)) p.property.symm).trans
          (insert_erase d p.val))
      right_inv := fun p => erase_insert .. }
  rw [Nat.card_congr (e.trans e'),Nat.card_eq_fintype_card,card_patterns]

section Recovery

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

private def outgoing (src : E → V) (S : Finset E) (v : V) : Finset E :=
  S.filter (fun e => src e = v)

private def flag (v w : V) : ℕ := if v=w then 1 else 0

/-- The unused arcs of a trail retain this balance, with the only possible
imbalance between its initial root and its current vertex. -/
def ResidualBalance (src dst : E → V) (root current : V) (S : Finset E) : Prop :=
  ∀ v, (outgoing src S v).card + flag root v = (outgoing dst S v).card + flag current v

private theorem card_filter_erase (src : E → V) (S : Finset E) (e : E) (he : e ∈ S) (v : V) :
    (outgoing src (S.erase e) v).card + flag (src e) v = (outgoing src S v).card := by
  have heq : outgoing src (S.erase e) v = (outgoing src S v).erase e := by
    ext d
    simp only [outgoing,mem_filter,mem_erase]
    tauto
  rw [heq]
  by_cases hv : src e=v
  · rw [flag,if_pos hv,Finset.card_erase_add_one]
    exact mem_filter.mpr ⟨he,hv⟩
  · have hn : e ∉ outgoing src S v := by simp [outgoing,hv]
    simp [flag,hv,Finset.erase_eq_of_notMem hn]

theorem residualBalance_erase (src dst : E → V) {root current : V} {S : Finset E}
    (h : ResidualBalance src dst root current S) {e : E} (he : e ∈ S)
    (hs : src e=current) : ResidualBalance src dst root (dst e) (S.erase e) := by
  intro v
  have hsrc := card_filter_erase src S e he v
  have hdst := card_filter_erase dst S e he v
  have hb := h v
  rw [hs] at hsrc
  omega

/-- A functional last-exit map obtained from the chosen outgoing arc at every
nonroot vertex. -/
def chosenExitNext (dst : E → V) (root : V) (last : {v : V // v ≠ root} → E)
    (v : {v : V // v ≠ root}) : Option {v : V // v ≠ root} :=
  if h : dst (last v) = root then none else some ⟨dst (last v),h⟩

omit [DecidableEq E] in
/-- If there are unused labels, a trail obeying local last exits can always
continue. This is the no-premature-stop step in the inverse BEST map. -/
theorem residual_has_move (src dst : E → V) (root current : V) (S : Finset E)
    (last : {v : V // v ≠ root} → E)
    (hrooted : Tree.Rooted (chosenExitNext dst root last))
    (hb : ResidualBalance src dst root current S)
    (hlast : ∀ v, (outgoing src S v.val).Nonempty → last v ∈ S)
    (hS : S.Nonempty) : ∃ e ∈ S, src e=current := by
  by_contra hn
  have hout : outgoing src S current = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e hh
    exact hn ⟨e,(mem_filter.mp hh).1,(mem_filter.mp hh).2⟩
  have hc : current=root := by
    have ht := hb current
    by_contra he
    simp [hout,flag,Ne.symm he] at ht
  subst current
  have balance (v : V) : (outgoing src S v).card = (outgoing dst S v).card :=
    Nat.add_right_cancel (hb v)
  have propagate (e : E) (he : e ∈ S) : (outgoing src S (dst e)).Nonempty := by
    apply Finset.card_pos.mp
    rw [balance]
    exact Finset.card_pos.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩
  have along (k : ℕ) (v : {v : V // v ≠ root})
      (hk : Tree.walk (chosenExitNext dst root last) k v = none)
      (hv : (outgoing src S v.val).Nonempty) : (outgoing src S root).Nonempty := by
    induction k generalizing v with
    | zero => simp [Tree.walk] at hk
    | succ k ih =>
      have hm := propagate (last v) (hlast v hv)
      by_cases he : dst (last v)=root
      · simpa only [he] using hm
      · let w : {v : V // v ≠ root} := ⟨dst (last v),he⟩
        exact ih w (by simpa [Tree.walk,chosenExitNext,he,w] using hk) hm
  obtain ⟨e,he⟩ := hS
  have hfirst : (outgoing src S (src e)).Nonempty := ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩
  have hroot : (outgoing src S root).Nonempty := by
    by_cases hf : src e=root
    · simpa only [hf] using hfirst
    · obtain ⟨k,hk⟩ := hrooted ⟨src e,hf⟩
      exact along k ⟨src e,hf⟩ hk hfirst
  simp [hout] at hroot

/-- A list of labelled arcs traversed in their listed direction. -/
inductive Trail (src dst : E → V) : V → List E → V → Prop
  | nil (v : V) : Trail src dst v [] v
  | cons (e : E) {l : List E} {v : V} :
      Trail src dst (dst e) l v → Trail src dst (src e) (e::l) v

/-- Construct the remainder of an Euler tour by repeatedly taking the earliest
unused arc at the current vertex. The local keys represent the order of the
outgoing lists, and each tree arc is last on its list. -/
theorem recover_ordered_trail (src dst : E → V) (key : E → ℕ) (root : V)
    (last : {v : V // v ≠ root} → E)
    (hrooted : Tree.Rooted (chosenExitNext dst root last))
    (hlastsrc : ∀ v, src (last v)=v.val)
    (hkey : ∀ e f, src e=src f → key e=key f → e=f)
    (hkeylast : ∀ v e, src e=v.val → e≠last v → key e<key (last v))
    (current : V) (S : Finset E) (hb : ResidualBalance src dst root current S)
    (hlast : ∀ v, (outgoing src S v.val).Nonempty → last v ∈ S) :
    ∃ l : List E, l.Nodup ∧ l.toFinset=S ∧ Trail src dst current l root ∧
      l.Pairwise (fun e f => src e=src f → key e<key f) := by
  classical
  have solve (n : ℕ) (current : V) (S : Finset E) (hs : S.card=n)
      (hb : ResidualBalance src dst root current S)
      (hlast : ∀ v, (outgoing src S v.val).Nonempty → last v ∈ S) :
      ∃ l : List E, l.Nodup ∧ l.toFinset=S ∧ Trail src dst current l root ∧
        l.Pairwise (fun e f => src e=src f → key e<key f) := by
    induction n using Nat.strong_induction_on generalizing current S with
    | h n ih =>
      rcases S.eq_empty_or_nonempty with he | he
      · subst S
        have hc : current=root := by
          by_contra! hn
          have h := hb current
          simp [outgoing,flag,Ne.symm hn] at h
        subst current
        exact ⟨[],by simp,by simp,Trail.nil _,by simp⟩
      · obtain ⟨e₀,he₀,hs₀⟩ := residual_has_move src dst root current S last hrooted hb hlast he
        let candidates := (outgoing src S current).image key
        have hne : candidates.Nonempty := ⟨key e₀,mem_image_of_mem _ (mem_filter.mpr ⟨he₀,hs₀⟩)⟩
        obtain ⟨e,he,hmin⟩ := mem_image.mp (candidates.min'_mem hne)
        have hes := (mem_filter.mp he).1
        have hsrc := (mem_filter.mp he).2
        have first (f : E) (hf : f ∈ S) (hfs : src f=current) : key e≤key f := by
          rw [hmin]
          exact candidates.min'_le _ (mem_image_of_mem _ (mem_filter.mpr ⟨hf,hfs⟩))
        have nextLast (v : {v : V // v ≠ root})
            (hv : (outgoing src (S.erase e) v.val).Nonempty) : last v ∈ S.erase e := by
          obtain ⟨f,hf⟩ := hv
          have hfs := (mem_filter.mp hf).2
          have hfS := (mem_erase.mp (mem_filter.mp hf).1).2
          have hfe := (mem_erase.mp (mem_filter.mp hf).1).1
          refine mem_erase.mpr ⟨?_,hlast v ⟨f,mem_filter.mpr ⟨hfS,hfs⟩⟩⟩
          intro hv
          have hfv : f≠last v := fun hh => hfe (hh.trans hv)
          have hh := hkeylast v f hfs hfv
          rw [hv] at hh
          have hfcur : src f=current := hfs.trans ((hlastsrc v).symm.trans (by rw [hv,hsrc]))
          exact (not_lt_of_ge (first f hfS hfcur)) hh
        have hn : (S.erase e).card < n := hs ▸ card_erase_lt_of_mem hes
        obtain ⟨l,hl,hls,htrail,hord⟩ :=
          ih _ hn (dst e) (S.erase e) rfl (residualBalance_erase src dst hb hes hsrc) nextLast
        have hnodup : e ∉ l := by
          intro hf
          have : e ∈ l.toFinset := List.mem_toFinset.mpr hf
          rw [hls] at this
          exact notMem_erase e S this
        refine ⟨e::l,List.nodup_cons.mpr ⟨hnodup,hl⟩,?_,?_,?_⟩
        · rw [List.toFinset_cons,hls,Finset.insert_erase hes]
        · rw [←hsrc]
          exact Trail.cons e htrail
        · apply List.pairwise_cons.mpr
          refine ⟨?_,hord⟩
          intro f hf hs'
          have hf' : f ∈ S.erase e := hls ▸ List.mem_toFinset.mpr hf
          have leq := first f (mem_erase.mp hf').2 (hs'.symm.trans hsrc)
          exact lt_of_le_of_ne leq (fun eq => (mem_erase.mp hf').1 (hkey e f hs' eq).symm)
  exact solve S.card current S rfl hb hlast

omit [DecidableEq V] [DecidableEq E] in
private theorem trail_cons_iff (src dst : E → V) {current terminal : V} {e : E} {l : List E} :
    Trail src dst current (e::l) terminal ↔ src e=current ∧ Trail src dst (dst e) l terminal := by
  constructor
  · intro h
    cases h with
    | cons _ hh => exact ⟨rfl,hh⟩
  · rintro ⟨rfl,h⟩
    exact Trail.cons e h

omit [DecidableEq V] in
/-- The ordered remainder is unique: two candidates must take the same first
unused arc at each vertex. -/
theorem ordered_trail_unique (src dst : E → V) (key : E → ℕ) (terminal : V)
    {current : V} {l l' : List E}
    (hl : l.Nodup) (hl' : l'.Nodup) (hs : l.toFinset=l'.toFinset)
    (ht : Trail src dst current l terminal) (ht' : Trail src dst current l' terminal)
    (ho : l.Pairwise (fun e f => src e=src f → key e<key f))
    (ho' : l'.Pairwise (fun e f => src e=src f → key e<key f)) : l=l' := by
  induction l generalizing l' current with
  | nil =>
    cases l' with
    | nil => rfl
    | cons f fs =>
      have hm : f ∈ ([] : List E).toFinset := hs.symm ▸ List.mem_toFinset.mpr (by simp)
      simp at hm
  | cons e es ih =>
    cases l' with
    | nil =>
      have hm : e ∈ ([] : List E).toFinset := hs ▸ List.mem_toFinset.mpr (by simp)
      simp at hm
    | cons f fs =>
      obtain ⟨se,te⟩ := (trail_cons_iff src dst).mp ht
      obtain ⟨sf,tf⟩ := (trail_cons_iff src dst).mp ht'
      obtain ⟨oe,oes⟩ := List.pairwise_cons.mp ho
      obtain ⟨of',ofs⟩ := List.pairwise_cons.mp ho'
      obtain ⟨ne,nes⟩ := List.nodup_cons.mp hl
      obtain ⟨nf,nfs⟩ := List.nodup_cons.mp hl'
      have hef : e=f := by
        by_contra hne
        have he : e ∈ f::fs := List.mem_toFinset.mp (hs ▸ List.mem_toFinset.mpr (by simp))
        have hf : f ∈ e::es := List.mem_toFinset.mp (hs.symm ▸ List.mem_toFinset.mpr (by simp))
        have hes := (List.mem_cons.mp he).resolve_left hne
        have hfs := (List.mem_cons.mp hf).resolve_left (Ne.symm hne)
        exact (not_lt_of_ge (oe f hfs (se.trans sf.symm)).le) (of' e hes (sf.trans se.symm))
      subst f
      have heq : es.toFinset=fs.toFinset := by
        have hh := congrArg (fun s : Finset E => s.erase e) hs
        have hne : e ∉ es.toFinset := fun hm => ne (List.mem_toFinset.mp hm)
        have hnf : e ∉ fs.toFinset := fun hm => nf (List.mem_toFinset.mp hm)
        simpa [List.toFinset_cons,Finset.erase_insert,hne,hnf] using hh
      rw [ih nes nfs heq te tf oes ofs]

end Recovery

/-- A label's key is its position in its source vertex's local order. -/
def localKey (orders : ∀ v : Pattern m, LocalOrder v) (e : Pattern (m+1)) : ℕ :=
  ((orders (prefixPattern e)).symm ⟨e,rfl⟩).val

private theorem localKey_eq (orders : ∀ v : Pattern m, LocalOrder v)
    (e : Pattern (m+1)) {v : Pattern m} (he : prefixPattern e=v) :
    localKey orders e = ((orders v).symm ⟨e,he⟩).val := by
  subst v
  rfl

private def orderedLast (orders : ∀ v : Pattern m, LocalOrder v)
    (v : {v : Pattern m // v ≠ prefixPattern a}) : Pattern (m+1) :=
  (orders v.val (Fin.last m)).val

/-- The only restriction on the local orders apart from the given first arc
is that their final nonroot slots form an in-arborescence. -/
def ValidLocalOrders (orders : ∀ v : Pattern m, LocalOrder v) (a : Pattern (m+1)) : Prop :=
  ((orders (prefixPattern a)) 0).val = a ∧
    Tree.Rooted (chosenExitNext suffixPattern (prefixPattern a) (orderedLast orders))

theorem extractOrder_valid (u : EulerTour m a) : ValidLocalOrders (extractOrder u) a := by
  refine ⟨extractOrder_root_first u,?_⟩
  have he : chosenExitNext suffixPattern (prefixPattern a) (orderedLast (extractOrder u)) =
      lastExitNext u := by
    funext v
    simp only [chosenExitNext,orderedLast,extractOrder_last,lastExitNext]
  rw [he]
  exact lastExit_rooted u

private theorem fullBalance (root : Pattern m) :
    ResidualBalance prefixPattern suffixPattern root root (univ : Finset (Pattern (m+1))) := by
  intro v
  congr 1
  have hl := degree (Fin.last m) v
  have hr := degree (0 : Fin (m+1)) v
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at hl hr
  exact hl.trans hr.symm

/-- Rooted local orders recover a unique complete labelled Euler list through
the finite greedy process. -/
theorem recover_local_orders (orders : ∀ v : Pattern m, LocalOrder v)
    (h : ValidLocalOrders orders a) :
    ∃! l : List (Pattern (m+1)),
      l.Nodup ∧ l.toFinset = univ ∧ Trail prefixPattern suffixPattern (prefixPattern a) l (prefixPattern a) ∧
      l.Pairwise (fun e f => prefixPattern e=prefixPattern f → localKey orders e<localKey orders f) := by
  classical
  let root := prefixPattern a
  let last : {v : Pattern m // v ≠ root} → Pattern (m+1) := orderedLast orders
  have hout (v : {v : Pattern m // v ≠ root}) : prefixPattern (last v)=v.val :=
    (orders v.val (Fin.last m)).property
  have hk (e f : Pattern (m+1)) (hsrc : prefixPattern e=prefixPattern f)
      (he : localKey orders e=localKey orders f) : e=f := by
    rw [localKey_eq orders e hsrc] at he
    change ((orders (prefixPattern f)).symm ⟨e,hsrc⟩).val =
      ((orders (prefixPattern f)).symm ⟨f,rfl⟩).val at he
    exact congrArg Subtype.val ((orders (prefixPattern f)).symm.injective (Fin.ext he))
  have hl (v : {v : Pattern m // v ≠ root}) (e : Pattern (m+1))
      (hs : prefixPattern e=v.val) (he : e ≠ last v) : localKey orders e < localKey orders (last v) := by
    rw [localKey_eq orders e hs,localKey_eq orders (last v) (hout v)]
    have hlast : (orders v.val).symm ⟨last v,hout v⟩ = Fin.last m :=
      (orders v.val).symm_apply_apply (Fin.last m)
    rw [hlast]
    have ht : (orders v.val).symm ⟨e,hs⟩ ≠ Fin.last m := by
      intro ht
      have hh := (orders v.val).symm.injective (ht.trans hlast.symm)
      exact he (congrArg Subtype.val hh)
    exact lt_of_le_of_ne (Fin.le_last _) (fun he => ht (Fin.ext he))
  obtain ⟨l,hn,hu,ht,ho⟩ := recover_ordered_trail prefixPattern suffixPattern (localKey orders)
    root last h.2 hout hk hl root univ (fullBalance root) (fun _ _ => mem_univ _)
  refine ⟨l,⟨hn,hu,ht,ho⟩,?_⟩
  rintro l' ⟨hn',hu',ht',ho'⟩
  exact ordered_trail_unique _ _ _ _ hn' hn (hu'.trans hu.symm) ht' ht ho' ho

theorem local_orders_first_arc (orders : ∀ v : Pattern m, LocalOrder v) (h : ValidLocalOrders orders a)
    {e : Pattern (m+1)} {l : List (Pattern (m+1))}
    (hu : (e::l).toFinset=univ)
    (ht : Trail prefixPattern suffixPattern (prefixPattern a) (e::l) (prefixPattern a))
    (ho : (e::l).Pairwise (fun e f => prefixPattern e=prefixPattern f → localKey orders e<localKey orders f)) :
    e=a := by
  have ha : a ∈ e::l := List.mem_toFinset.mp (hu.symm ▸ mem_univ a)
  by_contra he
  have hm : a ∈ l := (List.mem_cons.mp ha).resolve_left (Ne.symm he)
  have hs := ((trail_cons_iff prefixPattern suffixPattern).mp ht).1
  have hk := (List.pairwise_cons.mp ho).1 a hm hs
  have hf : localKey orders a = 0 := by
    change ((orders (prefixPattern a)).symm ⟨a,rfl⟩).val = (0 : Fin (m+1)).val
    have he : (⟨a,rfl⟩ : {e : Pattern (m+1) // prefixPattern e=prefixPattern a}) =
      (orders (prefixPattern a)) 0 := Subtype.ext h.1.symm
    rw [he, Equiv.symm_apply_apply]
  omega

private theorem extract_key_eq (u : EulerTour m a) {v : Pattern m}
    (i : Fin ((m+1).factorial)) (hi : prefixPattern (u.val i)=v) :
    localKey (extractOrder u) (u.val i) =
      ((localTimeOrder u v).symm ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩).val := by
  rw [localKey_eq _ _ hi]
  apply congrArg Fin.val
  apply (extractOrder u v).symm_apply_eq.mpr
  apply Subtype.ext
  change u.val i = u.val (localTimeOrder u v ((localTimeOrder u v).symm _)).val
  rw [OrderIso.apply_symm_apply]

theorem extract_key_strict (u : EulerTour m a) {i j : Fin ((m+1).factorial)}
    (hij : i < j) (he : prefixPattern (u.val i)=prefixPattern (u.val j)) :
    localKey (extractOrder u) (u.val i) < localKey (extractOrder u) (u.val j) := by
  rw [extract_key_eq u i he,extract_key_eq u j rfl]
  exact (localTimeOrder u _).symm.strictMono hij

/-- A tour consistent with given local orders extracts those exact orders. -/
theorem extract_eq_of_ordered_tour (u : EulerTour m a) (orders : ∀ v : Pattern m, LocalOrder v)
    (h : ∀ i j : Fin ((m+1).factorial), i < j →
      prefixPattern (u.val i)=prefixPattern (u.val j) →
      localKey orders (u.val i)<localKey orders (u.val j)) :
    extractOrder u = orders := by
  funext v
  let rank (i : Fin (m+1)) : Fin (m+1) := (orders v).symm (extractOrder u v i)
  have hrank : StrictMono rank := by
    intro i j hij
    let s := localTimeOrder u v i
    let t := localTimeOrder u v j
    have hs := (mem_filter.mp s.property).2
    have ht := (mem_filter.mp t.property).2
    have hl := h s.val t.val ((localTimeOrder u v).strictMono hij) (hs.trans ht.symm)
    rw [localKey_eq orders _ hs, localKey_eq orders _ ht] at hl
    exact hl
  have hid := hrank.eq_id
  apply Equiv.ext
  intro i
  apply (orders v).symm.injective
  simpa [rank] using congrFun hid i

private theorem trail_iff_boundary {V E : Type*} (src dst : E → V)
    (l : List E) (root terminal : V) :
    Trail src dst root l terminal ↔ root :: l.map dst = l.map src ++ [terminal] := by
  induction l generalizing root with
  | nil =>
    constructor
    · intro h; cases h; rfl
    · intro h; have he : root=terminal := (List.cons.inj h).1
      subst terminal
      exact Trail.nil _
  | cons e es ih =>
    rw [trail_cons_iff,ih]
    simp only [List.map_cons,List.cons_append,List.cons.injEq]
    exact ⟨fun h => ⟨h.1.symm,h.2⟩,fun h => ⟨h.1.symm,h.2⟩⟩

private theorem cyclic_ofFn {V E : Type*} (src dst : E → V) {N : ℕ}
    (hN : 0 < N) (f : Fin N → E) (r : V) :
    Trail src dst r (List.ofFn f) r ↔
      src (f ⟨0,hN⟩)=r ∧ ∀ i, dst (f i)=src (f (nextPosition i)) := by
  rw [trail_iff_boundary]
  simp only [List.map_ofFn]
  have leftAt (i : Fin N) :
      (r :: List.ofFn (dst ∘ f))[i.val+1]? = some (dst (f i)) := by
    simp [i.isLt]
  have rightAt (i : Fin N) :
      (List.ofFn (src ∘ f) ++ [r])[i.val+1]? =
        some (if i.val+1 < N then src (f (nextPosition i)) else r) := by
    by_cases hi : i.val+1 < N
    · rw [List.getElem?_append_left (by simpa using hi)]
      simp [hi,nextPosition,Nat.mod_eq_of_lt]
    · have hEq : i.val+1=N := by have := i.isLt; omega
      rw [List.getElem?_append_right (by simp [hEq])]
      simp [hEq]
  have wrap (i : Fin N) (hi : ¬ i.val+1 < N) : nextPosition i = ⟨0,hN⟩ := by
    have hh : i.val+1=N := by have := i.isLt; omega
    apply Fin.ext
    simp [nextPosition,hh]
  have rightZero :
      (List.ofFn (src ∘ f) ++ [r])[0]? = some (src (f ⟨0,hN⟩)) := by
    rw [List.getElem?_append_left (by simpa using hN)]
    simp [hN]
  constructor
  · intro he
    have hfirst : src (f ⟨0,hN⟩)=r := by
      have ht := congrArg (fun l : List V => l[0]?) he
      change some r = (List.ofFn (src ∘ f) ++ [r])[0]? at ht
      rw [rightZero] at ht
      exact (Option.some.inj ht).symm
    refine ⟨hfirst,fun i => ?_⟩
    have ht := congrArg (fun l : List V => l[i.val+1]?) he
    change (r :: List.ofFn (dst ∘ f))[i.val+1]? =
      (List.ofFn (src ∘ f) ++ [r])[i.val+1]? at ht
    rw [leftAt,rightAt] at ht
    by_cases hi : i.val+1 < N
    · exact Option.some.inj (by simpa [hi] using ht)
    · rw [wrap i hi,hfirst]
      exact Option.some.inj (by simpa [hi] using ht)
  · rintro ⟨hfirst,hstep⟩
    apply List.ext_getElem?
    intro j
    cases j with
    | zero =>
      change some r = (List.ofFn (src ∘ f) ++ [r])[0]?
      rw [rightZero,hfirst]
    | succ j =>
      by_cases hj : j<N
      · let i : Fin N := ⟨j,hj⟩
        change (r :: List.ofFn (dst ∘ f))[i.val+1]? =
          (List.ofFn (src ∘ f) ++ [r])[i.val+1]?
        rw [leftAt,rightAt]
        congr 1
        by_cases hi : i.val+1 < N
        · simpa [hi] using hstep i
        · simpa [hi,wrap i hi,hfirst] using hstep i
      · have hge : N≤j := by omega
        rw [List.getElem?_cons_succ,List.getElem?_ofFn,dif_neg hj,
          List.getElem?_append_right (by simp; omega)]
        have : 1 ≤ j+1-N := by omega
        simp only [List.length_ofFn]
        exact (List.getElem?_eq_none (by simpa)).symm

private theorem tour_list_trail (u : EulerTour m a) :
    Trail prefixPattern suffixPattern (prefixPattern a) (List.ofFn u.val) (prefixPattern a) := by
  apply (cyclic_ofFn prefixPattern suffixPattern (Nat.factorial_pos _) u.val _).mpr
  exact ⟨congrArg prefixPattern u.property.1,u.property.2⟩

private theorem tour_list_toFinset (u : EulerTour m a) :
    (List.ofFn u.val).toFinset = univ := by
  apply Finset.eq_univ_of_forall
  intro x
  exact List.mem_toFinset.mpr (List.mem_ofFn.mpr (u.val.surjective x))

private theorem List_get_surjective {E : Type*} [Fintype E] [DecidableEq E]
    (l : List E) (h : l.toFinset = univ) : Function.Surjective l.get := by
  intro x
  have hx : x∈l := List.mem_toFinset.mp (h.symm ▸ mem_univ x)
  exact List.mem_iff_get.mp hx

private noncomputable def arcListOrder (l : List (Pattern (m+1))) (hn : l.Nodup)
    (hu : l.toFinset=univ) : Fin ((m+1).factorial) ≃ Pattern (m+1) := by
  have hlen : (m+1).factorial = l.length := by
    rw [←List.toFinset_card_of_nodup hn,hu,card_univ,card_patterns]
  exact (finCongr hlen).trans (Equiv.ofBijective l.get
    ⟨hn.injective_get,List_get_surjective l hu⟩)

private theorem ofFn_arcListOrder (l : List (Pattern (m+1))) (hn : l.Nodup)
    (hu : l.toFinset=univ) : List.ofFn (arcListOrder l hn hu) = l := by
  have hlen : (m+1).factorial = l.length := by
    rw [←List.toFinset_card_of_nodup hn,hu,card_univ,card_patterns]
  change List.ofFn (fun i => l.get (finCongr hlen i)) = l
  calc
    _ = List.ofFn l.get := by
      apply List.ext_getElem?
      intro i
      simp only [List.getElem?_ofFn]
      split
      · rename_i hi
        rw [dif_pos (hlen ▸ hi)]
        rfl
      · rename_i hi
        rw [dif_neg (fun h => hi (hlen.symm ▸ h))]
    _ = l := List.ofFn_get l

/-- The Euler tour and the rooted local arc orders determine one another. -/
noncomputable def eulerLocalOrderEquiv (m : ℕ) (a : Pattern (m+1)) :
    EulerTour m a ≃ {orders : ∀ v : Pattern m, LocalOrder v // ValidLocalOrders orders a} := by
  classical
  let f := fun u : EulerTour m a => (⟨extractOrder u, extractOrder_valid u⟩ :
    {orders : ∀ v : Pattern m, LocalOrder v // ValidLocalOrders orders a})
  apply Equiv.ofBijective f
  constructor
  · intro u v h
    have ho : extractOrder u = extractOrder v := congrArg Subtype.val h
    have hu : (List.ofFn u.val).Pairwise (fun e f => prefixPattern e=prefixPattern f →
        localKey (extractOrder u) e<localKey (extractOrder u) f) :=
      List.pairwise_ofFn.mpr (fun _ _ hh => extract_key_strict u hh)
    have hv : (List.ofFn v.val).Pairwise (fun e f => prefixPattern e=prefixPattern f →
        localKey (extractOrder u) e<localKey (extractOrder u) f) := by
      rw [ho]
      exact List.pairwise_ofFn.mpr (fun _ _ hh => extract_key_strict v hh)
    have he := ordered_trail_unique prefixPattern suffixPattern (localKey (extractOrder u)) (prefixPattern a)
      (List.nodup_ofFn.mpr u.val.injective) (List.nodup_ofFn.mpr v.val.injective)
      ((tour_list_toFinset u).trans (tour_list_toFinset v).symm)
      (tour_list_trail u) (tour_list_trail v) hu hv
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have hi := congrArg (fun l : List (Pattern (m+1)) => l[i.val]?) he
    simpa [List.getElem?_ofFn,i.isLt] using hi
  · rintro ⟨orders,h⟩
    obtain ⟨l,⟨hn,hu,ht,ho⟩,_⟩ := recover_local_orders orders h
    let e := arcListOrder l hn hu
    have he : List.ofFn e = l := ofFn_arcListOrder l hn hu
    have hsteps := (cyclic_ofFn prefixPattern suffixPattern (Nat.factorial_pos _) e (prefixPattern a)).mp
      (he.symm ▸ ht)
    have hfirst : e ⟨0,Nat.factorial_pos _⟩ = a := by
      cases hh : List.ofFn e with
      | nil =>
        have hlen := congrArg List.length hh
        simp only [List.length_ofFn,List.length_nil] at hlen
        exact (Nat.factorial_ne_zero _ hlen).elim
      | cons b bs =>
        have hget := congrArg (fun l : List (Pattern (m+1)) => l[0]?) hh
        have hb : e ⟨0,Nat.factorial_pos _⟩ = b := by
          simpa [List.getElem?_ofFn,Nat.factorial_pos] using hget
        rw [hb]
        exact local_orders_first_arc orders h ((he.symm.trans hh) ▸ hu)
          ((he.symm.trans hh) ▸ ht) ((he.symm.trans hh) ▸ ho)
    let u : EulerTour m a := ⟨e,hfirst,hsteps.2⟩
    refine ⟨u,Subtype.ext ?_⟩
    apply extract_eq_of_ordered_tour u orders
    have hsort : (List.ofFn e).Pairwise (fun x y => prefixPattern x=prefixPattern y →
        localKey orders x<localKey orders y) := he.symm ▸ ho
    exact fun _ _ hij => List.pairwise_ofFn.mp hsort hij

abbrev Nonroot (a : Pattern (m+1)) := {v : Pattern m // v ≠ prefixPattern a}
abbrev Outgoing (v : Pattern m) := {e : Pattern (m+1) // prefixPattern e = v}

def destination (a : Pattern (m+1)) (v : Nonroot a) (e : Outgoing v.val) :
    Option (Nonroot a) :=
  if h : suffixPattern e.val = prefixPattern a then none else some ⟨suffixPattern e.val,h⟩

/-- Rooted arborescences count labels, so any parallel arcs contribute separately. -/
abbrev LastExitTrees (a : Pattern (m+1)) :=
  {t : ∀ v : Nonroot a, Outgoing v.val // Tree.Rooted (fun v => destination a v (t v))}

abbrev ValidOrders (a : Pattern (m+1)) :=
  {orders : ∀ v : Pattern m, LocalOrder v // ValidLocalOrders orders a}

private def extractTree (a : Pattern (m+1)) (o : ValidOrders a) : LastExitTrees a :=
  ⟨fun v => o.val v.val (Fin.last m),o.property.2⟩

/-- Given the rooted tree, the root's first slot and each nonroot final slot
are the only prescribed positions. -/
def anchorSlot (a : Pattern (m+1)) (v : Pattern m) : Fin (m+1) :=
  if v = prefixPattern a then 0 else Fin.last m

def anchorArc (a : Pattern (m+1)) (t : LastExitTrees a) (v : Pattern m) : Outgoing v :=
  if h : v = prefixPattern a then ⟨a,h.symm⟩ else t.val ⟨v,h⟩

abbrev AnchoredOrders (a : Pattern (m+1)) (t : LastExitTrees a) :=
  ∀ v : Pattern m, {o : LocalOrder v // o (anchorSlot a v) = anchorArc a t v}

private theorem last_of_anchored (a : Pattern (m+1)) (t : LastExitTrees a)
    (o : AnchoredOrders a t) (v : Nonroot a) :
    (o v.val).val (Fin.last m) = t.val v := by
  simpa only [anchorSlot,anchorArc,if_neg v.property,dif_neg v.property] using (o v.val).property

private def anchoredFiberEquiv (a : Pattern (m+1)) (t : LastExitTrees a) :
    {o : ValidOrders a // extractTree a o=t} ≃ AnchoredOrders a t where
  toFun o v := ⟨o.val.val v,by
    by_cases hv : v = prefixPattern a
    · subst v
      simpa only [anchorSlot,anchorArc,if_pos rfl,dif_pos rfl] using Subtype.ext o.val.property.1
    · have hh := congrFun (congrArg Subtype.val o.property) (⟨v,hv⟩ : Nonroot a)
      simpa only [anchorSlot,anchorArc,if_neg hv,dif_neg hv,extractTree] using hh⟩
  invFun o := by
    let orders := fun v => (o v).val
    have hfirst : ((orders (prefixPattern a)) 0).val = a := by
      have h := congrArg Subtype.val ((o (prefixPattern a)).property)
      simpa [orders,anchorSlot,anchorArc] using h
    have hroot : Tree.Rooted (chosenExitNext suffixPattern (prefixPattern a) (orderedLast orders)) := by
      have hf : chosenExitNext suffixPattern (prefixPattern a) (orderedLast orders) =
          (fun v => destination a v (t.val v)) := by
        funext v
        change destination a v ((o v.val).val (Fin.last m)) = destination a v (t.val v)
        rw [last_of_anchored a t o v]
      rw [hf]
      exact t.property
    refine ⟨⟨orders,hfirst,hroot⟩,Subtype.ext ?_⟩
    funext v
    exact last_of_anchored a t o v
  left_inv o := Subtype.ext (Subtype.ext rfl)
  right_inv o := by funext v; exact Subtype.ext rfl

private theorem anchored_card (a : Pattern (m+1)) (t : LastExitTrees a) :
    Nat.card (AnchoredOrders a t) = m.factorial ^ m.factorial := by
  classical
  rw [Nat.card_pi]
  simp_rw [count_local_order_fixed]
  simp [card_patterns]

/-- BEST for the permutation overlap multigraph, counting directed
Hamiltonian cycles modulo rotation through the fixed labelled starting arc. -/
theorem best_count (a : Pattern (m+1)) :
    HamiltonianCount m = Nat.card (LastExitTrees a) * m.factorial ^ m.factorial := by
  classical
  let _ := Fintype.ofFinite (LastExitTrees a)
  let e := (Equiv.sigmaFiberEquiv (extractTree a)).symm.trans
    (Equiv.sigmaCongrRight (anchoredFiberEquiv a))
  rw [count_euler_starting_arc a,Nat.card_congr (eulerLocalOrderEquiv m a),Nat.card_congr e,
    Nat.card_sigma]
  simp_rw [anchored_card]
  simp [Nat.card_eq_fintype_card]

/-- The BEST count in the same arborescence convention as the actual
overlap Laplacian. -/
theorem best_tree_count (a : Pattern (m+1)) :
    HamiltonianCount m = treeCount (prefixPattern a) * m.factorial ^ m.factorial :=
  best_count a

theorem best_laplacian_count (a : Pattern (m+1)) :
    (HamiltonianCount m : ℚ) =
      (laplacianMinor (prefixPattern a)).det * (m.factorial : ℚ)^m.factorial := by
  rw [best_tree_count a,Nat.cast_mul,Nat.cast_pow,laplacian_tree_count]

theorem best_matrix_tree (a : Pattern (m+1)) :
    (HamiltonianCount m : ℚ) =
      (Tree.minor (fun v : Nonroot a => Outgoing v.val) (destination a)).det *
        ((m.factorial:ℚ)^m.factorial) := by
  rw [best_count a,Nat.cast_mul,Nat.cast_pow,
    Tree.directed_matrix_tree (fun v : Nonroot a => Outgoing v.val) (destination a)]

end Best
end Overlap

#print axioms Overlap.Best.lastExit_rooted
#print axioms Overlap.Best.recover_ordered_trail
#print axioms Overlap.Best.recover_local_orders
#print axioms Overlap.Best.eulerLocalOrderEquiv
#print axioms Overlap.Best.best_tree_count
#print axioms Overlap.Best.best_laplacian_count
#print axioms Overlap.Best.best_matrix_tree
