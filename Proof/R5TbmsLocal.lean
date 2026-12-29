import R5TbmsGrove

/-! GroveBoard and GroveRun adapted to any endpoint with one outgoing edge.
    All guards and copies continue to use the full ambient model. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R5Tbms
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Nested
open Forest (After attach)
open More (Bands Setup Entry ValidTail Trail)
open Further (slab sprout)
open Grove (Seat Layer tree_cost mid)
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v w u : X} {I J S T : Finset X}
  {k q j n t : ℕ} {C : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ} {m o : Key}
  {α β : Ordinal.{0}}

def LocalRoom (W : Static L ((· < ·) : X → X → Prop)) (w : X) (α : Ordinal.{0}) :=
  ∀ C, Fits W C w → ∃ S, All W C S ∧ Below S w ∧ Strong W S α

theorem LocalRoom.down (h : LocalRoom W w α) (le : β ≤ α) : LocalRoom W w β := by
  intro C g
  obtain ⟨S,a,b,c⟩ := h C g
  exact ⟨S,a,b,c.down le⟩

theorem LocalRoom.zero : LocalRoom W w 0 := fun _ _ => ⟨∅,by simp [All],by simp [Below],.zero⟩

theorem LocalRoom.add (s : LocalRoom W w α) (t : LocalRoom W w β) : LocalRoom W w (α+β) := by
  intro C g
  obtain ⟨S,gs,bs,ss⟩ := s C g
  obtain ⟨T,gt,bt,st⟩ := t (C.more S) (Fits.more.mpr ⟨g,bs⟩)
  exact ⟨S ∪ T,Finset.forall_mem_union.mpr ⟨gs,fun _ ht => (Fits.more.mp (gt _ ht)).1⟩,
    Finset.forall_mem_union.mpr ⟨bs,bt⟩,ss.add st (fun _ ht => (Fits.more.mp (gt _ ht)).2)⟩

theorem LocalRoom.one (e : W.edge n w u) (l : L j n) : LocalRoom W w 1 := by
  intro C g
  obtain ⟨x,gx,xp⟩ := send e l g
  exact ⟨{x},by simpa [All] using gx,by simpa [Below] using W.valid xp,.one⟩

theorem LocalRoom.power (s : LocalRoom W w α) (e : W.edge n w u) (l : L j n) : LocalRoom W w (ω ^ α) := by
  intro C g
  obtain ⟨x,gx,xp⟩ := send e l g
  obtain ⟨S,gs,bs,ss⟩ := s (C.guard j x) (Fits.guard.mpr ⟨g,xp⟩)
  exact ⟨insert x S,(Finset.forall_mem_insert ..).mpr ⟨gx,fun _ ht => (Fits.guard.mp (gs _ ht)).1⟩,
    (Finset.forall_mem_insert ..).mpr ⟨W.valid xp,bs⟩,ss.power (k:=j) (fun _ ht => (Fits.guard.mp (gs _ ht)).2)⟩

theorem LocalRoom.mass (e : W.edge n w u) (l : L j n) {P : Trail} (h : ∀ Y ∈ P, LocalRoom W w (R Y)) :
    LocalRoom W w (More.mass P) := by
  induction P with
  | nil => exact .zero
  | cons Y D ih =>
    rw [More.mass]
    exact (ih fun _ h' => h _ (List.mem_cons_of_mem _ h')).add ((h _ (List.mem_cons_self ..)).power e l)

def Board (w : X) (δ : Bands) (W : Static L ((· < ·) : X → X → Prop)) (k q : ℕ) (ρ : ℕ → ℕ) (j : ℕ)
    (C : Env X) (m : Key) (t : ℕ) (V : Diagram) :=
  ∃ x T y, Seat δ W k q ρ x m t y T V ∧ Below T w ∧ W.edge j y w ∧ All W C (insert x T)

variable {δ : Bands} [IsWellOrder ℕ L]
section
variable (s : Setup W k q ρ δ j n)
variable (edge : W.edge n w u)
include s edge

theorem Board.seed (h : LocalRoom W w (R V)) (l : 0 < V.length) (g : Fits W C w) :
    Board w δ W k q ρ j C Nested.blank 0 V := by
  obtain ⟨x,gx,xp⟩ := send edge s.step g
  obtain ⟨S,gs,b,c⟩ := h (C.guard j x) (Fits.guard.mpr ⟨g,xp⟩)
  have kj := _root_.trans s.lo (show L q j by rw [←s.scale.low.base];exact mid s _)
  exact ⟨x,S,x,.base l (c.mono (Finset.subset_insert ..))
    (fun _ ht => W.weaken (Fits.guard.mp (gs _ ht)).2 kj),b,xp,
    (Finset.forall_mem_insert ..).mpr ⟨gx,fun _ ht => (Fits.guard.mp (gs _ ht)).1⟩⟩

theorem Board.init (r : Board w δ W k q ρ j C Nested.blank 0 V) (g : Fits W C w) :
    Board w δ W k q ρ j C ⟨V.length+1,[]⟩ (V.length+1) (V ++ slab V.length) := by
  obtain ⟨x,T,y,a,b,e,f⟩ := r
  obtain ⟨z,v,gz,gv,zv,vp⟩ := Higher.pair edge s.step (C:=(C.guard j y).more T)
    (Fits.more.mpr ⟨Fits.guard.mpr ⟨g,e⟩,b⟩)
  obtain ⟨l,iz⟩ := Fits.more.mp gz
  obtain ⟨gz',yz⟩ := Fits.guard.mp l
  have gv' := (Fits.guard.mp (Fits.more.mp gv).1).1
  refine ⟨_,_,_,a.push (.init (s.scale.low.floor (W.weaken yz (mid s 0)))
    (s.scale.low.floor (W.weaken zv (mid s 0)))) iz,
    Finset.forall_mem_union.mpr ⟨b,by simp [W.valid (W.trans zv vp),W.valid vp]⟩,W.trans zv vp,?_⟩
  rw [←Finset.insert_union];exact Finset.forall_mem_union.mpr ⟨f,by simp [gz',gv']⟩

theorem Board.more (r : Board w δ W k q ρ j C m t V) (g : Fits W C w)
    (u : Global m t V.length o B ∨ ∃ P a b d, Use m P a b d ∧ Local P a b d t V.length o B) :
    Board w δ W k q ρ j C o (V.length+1) (V ++ B) := by
  obtain ⟨x,T,y,a,b,e,f⟩ := r
  obtain ⟨z,gz,zp⟩ := send edge s.step (C:=(C.guard j y).more T)
    (Fits.more.mpr ⟨Fits.guard.mpr ⟨g,e⟩,b⟩)
  obtain ⟨l,iz⟩ := Fits.more.mp gz
  obtain ⟨gz',yz⟩ := Fits.guard.mp l
  have yq := s.scale.low.floor (W.weaken yz (mid s 0))
  have h : Layer δ W k q ρ m t V.length y z {z} B o := by
    rcases u with w|⟨P,a,b,d,use,loc⟩
    · exact .tip w yq
    exact .knot use loc (W.weaken yz (mid s _)) yq
  refine ⟨_,_,_,a.push h iz,Finset.forall_mem_union.mpr ⟨b,by simpa using W.valid zp⟩,zp,?_⟩
  rw [←Finset.insert_union];exact Finset.forall_mem_union.mpr ⟨f,by simpa⟩

theorem Board.close (fund : Next.Fund Further.root W k q) (r : Board w δ W k q ρ j C m t V) (g : Fits W C w)
    (p : Path IBLP.D V) : ∃ S, All W C S ∧ Below S w ∧ Strong W S (R V) := by
  obtain ⟨x,T,y,a,b,e,f⟩ := r
  have yq := s.scale.low.floor (W.weaken e (mid s 0))
  have xp := W.valid (a.high yq)
  obtain ⟨z,gz,zp⟩ := send edge s.step (C:=(C.guard j y).more T)
    (Fits.more.mpr ⟨Fits.guard.mpr ⟨g,e⟩,b⟩)
  obtain ⟨l,iz⟩ := Fits.more.mp gz
  obtain ⟨gz',yz⟩ := Fits.guard.mp l
  refine ⟨insert x (T ∪ {z}),by rw [←Finset.insert_union];exact Finset.forall_mem_union.mpr ⟨f,by simpa⟩,
    (Finset.forall_mem_insert ..).mpr ⟨xp,Finset.forall_mem_union.mpr ⟨b,by simpa using W.valid zp⟩⟩,?_⟩
  cases a with
  | base _ c _ => exact c.mono (Finset.insert_subset_insert _ Finset.subset_union_left)
  | @push m o t y₀ z₀ S T V B h w i =>
    have a : After W k y T {z} [] := by
      refine ⟨Path.ofPrefix List.nil_prefix,⟨?_,by simpa using W.weaken (s.scale.low.floor (W.weaken yz (mid s 0))) s.lo⟩,?_⟩
      · rw [rank_empty,zero_add];exact .one
      simp only [Finset.mem_singleton,forall_eq];exact fun _ ht => iz _ (Finset.mem_union_right _ ht)
    rw [Finset.union_assoc]
    simpa only [attach,List.map_nil,List.append_nil] using tree_cost fund s.scale s.pay s.lo h w i a (by simpa [attach] using p)

theorem Board.bundle {a b : ℕ} {P : Trail} (r : Board w δ W k q ρ j C m t V) (g : Fits W C w)
    (ent : Entry m t a b V.length o) (val : ValidTail P) (ne : P ≠ []) (payment : LocalRoom W w (More.mass P)) :
    Board w δ W k q ρ j C o (V.length+1) (V ++ More.body a b V.length P) := by
  obtain ⟨x,T,y,d,bt,e,f⟩ := r
  obtain ⟨z,gz,zp⟩ := send edge s.step (C:=(C.guard j y).more T)
    (Fits.more.mpr ⟨Fits.guard.mpr ⟨g,e⟩,bt⟩)
  obtain ⟨l,iz⟩ := Fits.more.mp gz
  obtain ⟨gz',yz⟩ := Fits.guard.mp l
  obtain ⟨J,gj,bj,sj⟩ := (payment.add (.one edge s.step)) (C.guard δ.high z) (Fits.guard.mpr ⟨g,W.weaken zp s.hi⟩)
  have idx : Index W δ.high z J (More.mass P) := ⟨sj,fun _ ht => (Fits.guard.mp (gj _ ht)).2⟩
  have h := d.push (.bundle ent ⟨val,ne⟩ (W.weaken yz (_root_.trans s.scale.rise s.hi)) idx
    (W.weaken yz (mid s _)) (s.scale.low.floor (W.weaken yz (mid s 0))) s.scale.top) iz
  refine ⟨_,_,_,h,Finset.forall_mem_union.mpr ⟨bt,(Finset.forall_mem_insert ..).mpr ⟨W.valid zp,bj⟩⟩,zp,?_⟩
  rw [←Finset.insert_union]
  exact Finset.forall_mem_union.mpr ⟨f,(Finset.forall_mem_insert ..).mpr ⟨gz',fun _ ht => (Fits.guard.mp (gj _ ht)).1⟩⟩


end

theorem local_board (edge : W.edge n w u) (s : Setup W k q ρ δ j n) (f : Next.Fund Further.root W k q)
    (h : LocalRoom W w α) (r : Grove.Run α m t V) : ∀ C, Fits W C w → Board w δ W k q ρ j C m t V := by
  induction r with
  | seed _ l v =>
    intro C g
    refine Board.seed s edge ?_ l g
    intro D e
    obtain ⟨S,a,b,c⟩ := h D e
    exact ⟨S,a,b,c.down v⟩
  | init _ ih => exact fun C g => (ih C g).init s edge g
  | next _ u ih => exact fun C g => (ih C g).more s edge g u
  | bundle _ ent val ne _ ih rec =>
    intro C g
    refine (ih C g).bundle s edge g ent val ne (LocalRoom.mass edge s.step ?_)
    intro Y hy
    by_cases e : Y = []
    · rw [e,rank_empty];exact .zero
    have u := rec _ hy e
    exact fun D a => (u D a).close s edge f a (val _ hy)
  | restart _ p _ l v ih =>
    intro C g
    refine Board.seed s edge ?_ l g
    intro D e
    obtain ⟨S,a,b,c⟩ := (ih D e).close s edge f e p
    exact ⟨S,a,b,c.down v⟩

theorem local_built (edge : W.edge n w u) (s : Setup W k q ρ δ j n) (f : Next.Fund Further.root W k q)
    (h : LocalRoom W w α) (g : Grove.Built α V) : LocalRoom W w (R V) := by
  obtain ⟨p,_,_,r⟩ := g
  exact fun C e => (local_board edge s f h r C e).close s edge f e p

#print axioms local_built
end
end OrdinalBridge.TbmsLower.Higher.Multi.R5Tbms
