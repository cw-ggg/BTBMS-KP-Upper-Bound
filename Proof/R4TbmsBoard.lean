import R4TbmsCost

/-! Adapt SlabBoard to handle decorated packets after the initial slab. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R4Tbms
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Nested
open Forest (After attach)
open More (RoomAt Bands Setup Entry ValidTail Trail)
open Further (slab sprout)
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j n t : ℕ} {C : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ} {m o : Key}

def Board (δ : Bands) (W : Static L ((· < ·) : X → X → Prop)) (k q : ℕ) (ρ : ℕ → ℕ) (j : ℕ)
    (C : Env X) (m : Key) (t : ℕ) (V : Diagram) :=
  ∃ x T y, Seat δ W k q ρ x m t y T V ∧ Below T W.p ∧ W.edge j y W.p ∧ All W C (insert x T)

variable {δ : Bands} [IsWellOrder ℕ L]
theorem mid (s : Setup W k q ρ δ j n) (i : ℕ) : L (ρ i) j :=
  _root_.trans (s.scale.below i) (_root_.trans s.scale.rise s.hi)

variable (s : Setup W k q ρ δ j n)
include s

theorem Board.seed (h : RoomAt W (R V)) (l : 0 < V.length) (g : Fits W C W.p) :
    Board δ W k q ρ j C Nested.blank 0 V := by
  obtain ⟨x,gx,xp⟩ := send (W.initial n) s.step g
  obtain ⟨S,gs,b,c⟩ := h (C.guard j x) (Fits.guard.mpr ⟨g,xp⟩)
  have kj := _root_.trans s.lo (show L q j by rw [←s.scale.low.base];exact mid s _)
  exact ⟨x,S,x,.base l (c.mono (Finset.subset_insert ..))
    (fun _ ht => W.weaken (Fits.guard.mp (gs _ ht)).2 kj),b,xp,
    (Finset.forall_mem_insert ..).mpr ⟨gx,fun _ ht => (Fits.guard.mp (gs _ ht)).1⟩⟩

theorem Board.init (r : Board δ W k q ρ j C Nested.blank 0 V) (g : Fits W C W.p) :
    Board δ W k q ρ j C ⟨V.length+1,[]⟩ (V.length+1) (V ++ slab V.length) := by
  obtain ⟨x,T,y,a,b,e,f⟩ := r
  obtain ⟨z,v,gz,gv,zv,vp⟩ := Higher.pair (W.initial n) s.step (C:=(C.guard j y).more T)
    (Fits.more.mpr ⟨Fits.guard.mpr ⟨g,e⟩,b⟩)
  obtain ⟨l,iz⟩ := Fits.more.mp gz
  obtain ⟨gz',yz⟩ := Fits.guard.mp l
  have gv' := (Fits.guard.mp (Fits.more.mp gv).1).1
  refine ⟨_,_,_,a.push (.init (s.scale.low.floor (W.weaken yz (mid s 0)))
    (s.scale.low.floor (W.weaken zv (mid s 0)))) iz,
    Finset.forall_mem_union.mpr ⟨b,by simp [W.valid (W.trans zv vp),W.valid vp]⟩,W.trans zv vp,?_⟩
  rw [←Finset.insert_union];exact Finset.forall_mem_union.mpr ⟨f,by simp [gz',gv']⟩

theorem Board.more (r : Board δ W k q ρ j C m t V) (g : Fits W C W.p)
    (u : Global m t V.length o B ∨ ∃ P a b d, Use m P a b d ∧ Local P a b d t V.length o B) :
    Board δ W k q ρ j C o (V.length+1) (V ++ B) := by
  obtain ⟨x,T,y,a,b,e,f⟩ := r
  obtain ⟨z,gz,zp⟩ := send (W.initial n) s.step (C:=(C.guard j y).more T)
    (Fits.more.mpr ⟨Fits.guard.mpr ⟨g,e⟩,b⟩)
  obtain ⟨l,iz⟩ := Fits.more.mp gz
  obtain ⟨gz',yz⟩ := Fits.guard.mp l
  have yq := s.scale.low.floor (W.weaken yz (mid s 0))
  have h : Layer δ W k q ρ m t V.length y z {z} B o 0 := by
    rcases u with w|⟨P,a,b,d,use,loc⟩
    · exact .tip w yq
    exact .knot use loc (W.weaken yz (mid s _)) yq
  refine ⟨_,_,_,a.push h iz,Finset.forall_mem_union.mpr ⟨b,by simpa using W.valid zp⟩,zp,?_⟩
  rw [←Finset.insert_union];exact Finset.forall_mem_union.mpr ⟨f,by simpa⟩

theorem Board.close {cut : Ordinal.{0}} (gate : Fence cut (typein L q)) (fund : Next.Fund Further.root W k q) (r : Board δ W k q ρ j C m t V) (g : Fits W C W.p)
    (p : Path IBLP.D V) (lt : R V < cut) : ∃ S, All W C S ∧ Below S W.p ∧ Strong W S (R V) := by
  obtain ⟨x,T,y,a,b,e,f⟩ := r
  have yq := s.scale.low.floor (W.weaken e (mid s 0))
  have xp := W.valid (a.high yq)
  obtain ⟨z,gz,zp⟩ := send (W.initial n) s.step (C:=(C.guard j y).more T)
    (Fits.more.mpr ⟨Fits.guard.mpr ⟨g,e⟩,b⟩)
  obtain ⟨l,iz⟩ := Fits.more.mp gz
  obtain ⟨gz',yz⟩ := Fits.guard.mp l
  refine ⟨insert x (T ∪ {z}),by rw [←Finset.insert_union];exact Finset.forall_mem_union.mpr ⟨f,by simpa⟩,
    (Finset.forall_mem_insert ..).mpr ⟨xp,Finset.forall_mem_union.mpr ⟨b,by simpa using W.valid zp⟩⟩,?_⟩
  cases a with
  | base _ c _ => exact c.mono (Finset.insert_subset_insert _ Finset.subset_union_left)
  | @push m o t y₀ z₀ S T V B shift h w i =>
    have a : After W k y T {z} [] := by
      refine ⟨Path.ofPrefix List.nil_prefix,⟨?_,by simpa using W.weaken (s.scale.low.floor (W.weaken yz (mid s 0))) s.lo⟩,?_⟩
      · rw [rank_empty,zero_add];exact .one
      simp only [Finset.mem_singleton,forall_eq];exact fun _ ht => iz _ (Finset.mem_union_right _ ht)
    rw [Finset.union_assoc]
    simpa only [attach,List.map_nil,List.append_nil] using tree_cost gate fund s.scale s.pay s.lo h w i a (by simpa [attach] using p) (by simpa [attach] using lt)

theorem Board.bundle {a b shift : ℕ} {P : Trail} (r : Board δ W k q ρ j C m t V) (g : Fits W C W.p)
    (ent : Entry m t a b V.length o) (val : ValidTail P) (ne : P ≠ [])
    (exit : shift = 0 ∨ (shift = 2 ∧ P = [[]])) (payment : RoomAt W (More.mass P)) :
    Board δ W k q ρ j C o (V.length+1+shift) (V ++ More.body a b V.length P) := by
  obtain ⟨x,T,y,d,bt,e,f⟩ := r
  obtain ⟨z,gz,zp⟩ := send (W.initial n) s.step (C:=(C.guard j y).more T)
    (Fits.more.mpr ⟨Fits.guard.mpr ⟨g,e⟩,bt⟩)
  obtain ⟨l,iz⟩ := Fits.more.mp gz
  obtain ⟨gz',yz⟩ := Fits.guard.mp l
  obtain ⟨J,gj,bj,sj⟩ := (payment.add (.one s.step)) (C.guard δ.high z) (Fits.guard.mpr ⟨g,W.weaken zp s.hi⟩)
  have idx : Index W δ.high z J (More.mass P) := ⟨sj,fun _ ht => (Fits.guard.mp (gj _ ht)).2⟩
  have h := d.push (.bundle ent ⟨val,ne⟩ exit (W.weaken yz (_root_.trans s.scale.rise s.hi)) idx
    (W.weaken yz (mid s _)) (s.scale.low.floor (W.weaken yz (mid s 0))) s.scale.top) iz
  refine ⟨_,_,_,h,Finset.forall_mem_union.mpr ⟨bt,(Finset.forall_mem_insert ..).mpr ⟨W.valid zp,bj⟩⟩,zp,?_⟩
  rw [←Finset.insert_union]
  exact Finset.forall_mem_union.mpr ⟨f,(Finset.forall_mem_insert ..).mpr ⟨gz',fun _ ht => (Fits.guard.mp (gj _ ht)).1⟩⟩

#print axioms Board.seed
#print axioms Board.init
#print axioms Board.more
#print axioms Board.close
#print axioms Board.bundle
end
end OrdinalBridge.TbmsLower.Higher.Multi.R4Tbms
