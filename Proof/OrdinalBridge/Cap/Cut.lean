import OrdinalBridge.High.Values

/-! Two independent indices under one intermediate point. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi
open Ordinal TBMS.PTO
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z : X} {I J S T : Finset X}
  {k q j : ℕ} {θ a b d : Ordinal.{0}} {C : Env X} {H : Tag W k}

/-- Keep the lower edge from the copied intermediate point to the old pivot.
This uses the last clause of `Static.reflect` at a point other than the pivot. -/
theorem reflect_source (l : L k q) (r : W.edge k y z) (my : y ∈ S) (e : W.edge q x z) (m : x ∈ S) (g : All W C S)
    (b : Below S z) (A : Finset ℕ) :
    ∃ f, Copy W A S f ∧ All W C (S.image f) ∧ Below (S.image f) x ∧
      W.edge k (f y) x := by
  let J := insert k A
  let D := C.pts ∪ S
  let E := D.orderIsoOfFin rfl
  let c : D := ⟨x,Finset.mem_union_right _ m⟩
  let F (i : Fin D.card) := (E i).val
  have rd (t : D) : F (E.symm t) = t.val := congrArg Subtype.val (E.apply_symm_apply t)
  have bd (t : D) : t.val < z := by
    rcases Finset.mem_union.mp t.property with h|h
    · exact ((g _ m).1 _ h).trans (W.valid e)
    · exact b _ h
  obtain ⟨G,inc,small,fix,keep,top⟩ := W.reflect F (E.symm c) (θ:=q) (u:=z) (J ∪ C.guards.image Prod.fst)
    (fun _ _ l => E.strictMono l) (fun i => bd (E i)) (by rw [rd]; exact e)
  rw [rd] at small top
  let f (t : X) := if h : t ∈ D then G (E.symm ⟨t,h⟩) else t
  have val (t : X) (h : t ∈ D) : f t = G (E.symm ⟨t,h⟩) := dif_pos h
  have copy : Copy W (J ∪ C.guards.image Prod.fst) D f := by
    constructor
    · intro t ht u hu l
      rw [val t ht,val u hu]
      exact inc _ _ (E.symm.strictMono (show (⟨t,ht⟩ : D) < ⟨u,hu⟩ from l))
    · intro i hi t ht u hu p
      rw [val t ht,val u hu]
      exact keep i hi _ _ (by rw [rd,rd]; exact p)
  have left : C.pts ⊆ D := Finset.subset_union_left
  have right : S ⊆ D := Finset.subset_union_right
  have fixed (t : X) (h : t ∈ C.pts) : f t = t := by
    rw [val t (left h)]
    exact (fix _ (E.symm.strictMono (show (⟨t,left h⟩ : D) < c from (g _ m).1 t h))).trans (rd _)
  refine ⟨f,copy.restrict ((Finset.subset_insert ..).trans Finset.subset_union_left) right,?_,?_,?_⟩
  · intro u hu
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
    constructor
    · intro w hw
      exact (fixed w hw).symm.trans_lt (copy.inc _ (left hw) _ (right ht) ((g _ ht).1 _ hw))
    · intro w hw
      have p := copy.keep w.1 (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.fst hw)) _ (left (C.sub _ hw)) _ (right ht)
        ((g _ ht).2 _ hw)
      rwa [fixed w.2 (C.sub _ hw)] at p
  · intro u hu
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
    rw [val t (right ht)]
    exact small _
  · rw [val y (right my)]
    exact top k (Finset.mem_union_left _ (Finset.mem_insert_self ..)) l
      (E.symm ⟨y,right my⟩) (by rw [rd];exact r)

/-- The reserve after `y` is guarded at the high level `q`. -/
def Frame (H : Tag W k) (q : ℕ) (x : X) (I : Finset X) (y : X) (d : Ordinal.{0}) :=
  ∃ A D, I = A ∪ insert y D ∧ H.ok x A ∧ Below A y ∧ W.edge q x y ∧ Index W q y D d

theorem Frame.support (h : Frame H q x S y θ) :
    ∃ A, ∀ f, Copy W A (insert x S) f → Frame H q (f x) (S.image f) (f y) θ := by
  obtain ⟨I,J,rfl,v,l,e,u⟩ := h
  obtain ⟨A,d⟩ := H.support v
  obtain ⟨B,r⟩ := u.support
  refine ⟨insert q (A ∪ B),fun f c => ?_⟩
  have sub : insert y J ⊆ insert x (I ∪ insert y J) := Finset.subset_union_right.trans (Finset.subset_insert ..)
  have sub' : I ⊆ insert x (I ∪ insert y J) := Finset.subset_union_left.trans (Finset.subset_insert ..)
  have my := sub (Finset.mem_insert_self ..)
  rw [Finset.image_union,Finset.image_insert]
  refine ⟨_,_,rfl,d f (c.restrict (Finset.subset_union_left.trans (Finset.subset_insert ..))
    (Finset.insert_subset_insert _ Finset.subset_union_left)),?_,
    c.keep _ (Finset.mem_insert_self ..) _ (Finset.mem_insert_self ..) _ my e,
    r f (c.restrict (Finset.subset_union_right.trans (Finset.subset_insert ..)) sub)⟩
  intro w hw
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hw
  exact c.inc _ (sub' ht) _ my (l t ht)

theorem Frame.mem (h : Frame H q x I y d) : y ∈ I := by
  obtain ⟨A,D,rfl,_⟩ := h; simp

theorem Frame.high (h : Frame H q x I y d) : W.edge q x y := by
  obtain ⟨_,_,_,_,_,e,_⟩ := h;exact e

theorem Frame.edge (h : Frame H q x I y d) (l : L k q) : ∀ t ∈ I, W.edge k x t := by
  obtain ⟨A,D,rfl,v,_,e,w⟩ := h
  exact Finset.forall_mem_union.mpr ⟨H.edge v,(Finset.forall_mem_insert ..).mpr
    ⟨W.weaken e l,fun _ ht => W.weaken (W.trans e (w.2 _ ht)) l⟩⟩

/-- The Veblen index follows the reserve. Its guard uses the low level. -/
def Mark (H : Tag W k) (q : ℕ) (d θ : Ordinal.{0}) (x : X) (S : Finset X) : Prop :=
  ∃ I y J, S = I ∪ J ∧ Frame H q x I y d ∧ Index W k y J θ ∧ ∀ t ∈ J, Below I t

theorem Mark.support (h : Mark H q d θ x S) :
    ∃ A, ∀ f, Copy W A (insert x S) f → Mark H q d θ (f x) (S.image f) := by
  obtain ⟨I,y,J,rfl,v,u,l⟩ := h
  obtain ⟨A,a⟩ := v.support
  obtain ⟨B,r⟩ := u.support
  refine ⟨A ∪ B,fun f c => ?_⟩
  have i : I ⊆ insert x (I ∪ J) := Finset.subset_union_left.trans (Finset.subset_insert ..)
  have j : J ⊆ insert x (I ∪ J) := Finset.subset_union_right.trans (Finset.subset_insert ..)
  rw [Finset.image_union]
  refine ⟨_,_,_,rfl,a f (c.restrict Finset.subset_union_left
    (Finset.insert_subset_insert _ Finset.subset_union_left)),
    r f (c.restrict Finset.subset_union_right (Finset.insert_subset (i v.mem) j)),?_⟩
  intro w hw t ht
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ht
  exact c.inc _ (i hb) _ (j hs) (l s hs _ hb)

theorem Mark.edge (h : Mark H q d θ x S) (l : L k q) : ∀ t ∈ S, W.edge k x t := by
  obtain ⟨_,_,_,rfl,v,u,_⟩ := h
  exact Finset.forall_mem_union.mpr ⟨v.edge l,fun _ ht => W.trans (W.weaken v.high l) (u.2 _ ht)⟩

def marked (H : Tag W k) (l : L k q) (d θ : Ordinal.{0}) : Tag W k where
  ok := Mark H q d θ
  support h := h.support
  edge h := h.edge l

/-- Reflect at `y`, keeping `x` fixed. The original reserve beyond `y`
can now be reduced independently of the new copy below `y`. -/
theorem compress (v : Frame H q x I y d) (u : Index W k y J θ) (o : ∀ t ∈ J, Below I t)
    (g : All W C (insert x (I ∪ J))) (e : W.edge k y z) (i : Below I z) (b : Below J z) :
    ∃ S, Mark H q d θ x S ∧ Below S y ∧ All W C S := by
  have h : Mark H q d θ x (I ∪ J) := ⟨_,_,_,rfl,v,u,o⟩
  obtain ⟨A,t⟩ := h.support
  have m := Finset.mem_insert_self x (I ∪ J)
  have bound : Below (insert x (I ∪ J)) z := (Finset.forall_mem_insert ..).mpr
    ⟨(W.valid v.high).trans (W.valid e),Finset.forall_mem_union.mpr ⟨i,b⟩⟩
  obtain ⟨f,c,p,r,_,fix⟩ := reflect_fixed e (Finset.mem_insert_of_mem (Finset.mem_union_left _ v.mem)) g bound A
  have a := t f c
  rw [fix _ m (W.valid v.high)] at a
  rw [Finset.image_insert] at p r
  exact ⟨_,a,fun _ ht => r _ (Finset.mem_insert_of_mem ht),fun _ ht => p _ (Finset.mem_insert_of_mem ht)⟩

#print axioms compress
end
end OrdinalBridge.TbmsLower.Higher.Multi
