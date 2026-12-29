import R5TbmsGrade

/-! Restore the lower edge of a closed crown as the origin of a new root.
    The fixed environment may be extended below its left endpoint. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R5Tbms
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Nested
open Forest (After attach)
open More (Bands Setup Entry ValidTail Trail)
open Further (Pool after_guard)
open Grove (Seat Layer tree_cost mid)
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v w u : X} {I J S T : Finset X}
  {k q j n t : ℕ} {C D : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ} {m o : Key}
  {α β : Ordinal.{0}} {δ : Bands}

theorem pool_add (s : Pool W C j w α) (t : Pool W C j w β) : Pool W C j w (α+β) := by
  intro D g
  obtain ⟨S,gs,bs,ss⟩ := s D g
  have h : Extends W C (D.more S) j w := ⟨Fits.more.mpr ⟨g.1,bs⟩,fun _ ht e =>
    Fits.more.mpr ⟨g.2 _ ht e,fun _ hs => (bs _ hs).trans (W.valid e)⟩⟩
  obtain ⟨T,gt,bt,st⟩ := t (D.more S) h
  exact ⟨S ∪ T,Finset.forall_mem_union.mpr ⟨gs,fun _ ht => (Fits.more.mp (gt _ ht)).1⟩,
    Finset.forall_mem_union.mpr ⟨bs,bt⟩,ss.add st (fun _ ht => (Fits.more.mp (gt _ ht)).2)⟩

theorem pool_zero : Pool W C j w 0 := fun _ _ => ⟨∅,by simp [All],by simp [Below],.zero⟩

theorem pool_mass (e : W.edge n w u) (l : L j n) {P : Trail} (h : ∀ Y ∈ P, Pool W C j w (R Y)) :
    Pool W C j w (More.mass P) := by
  induction P with
  | nil => exact pool_zero
  | cons Y D ih =>
    rw [More.mass]
    exact pool_add (ih fun _ h' => h _ (List.mem_cons_of_mem _ h')) ((h _ (List.mem_cons_self ..)).power e l)

variable [IsWellOrder ℕ L]
section
variable (s : Setup W k q ρ δ j n)
variable (edge : W.edge n w u)
include s edge

theorem Board.pool_seed (h : Pool W D j w (R V)) (l : 0 < V.length) (g : Extends W D C j w) :
    Board w δ W k q ρ j C Nested.blank 0 V := by
  obtain ⟨x,gx,xp⟩ := send edge s.step g.1
  obtain ⟨S,gs,b,c⟩ := h (C.guard j x) (after_guard g xp)
  have kj := _root_.trans s.lo (show L q j by rw [←s.scale.low.base];exact mid s _)
  exact ⟨x,S,x,.base l (c.mono (Finset.subset_insert ..))
    (fun _ ht => W.weaken (Fits.guard.mp (gs _ ht)).2 kj),b,xp,
    (Finset.forall_mem_insert ..).mpr ⟨gx,fun _ ht => (Fits.guard.mp (gs _ ht)).1⟩⟩

theorem Board.pool_bundle {a b : ℕ} {P : Trail} (r : Board w δ W k q ρ j C m t V) (g : Extends W D C j w)
    (ent : Entry m t a b V.length o) (val : ValidTail P) (ne : P ≠ []) (payment : Pool W D j w (More.mass P)) :
    Board w δ W k q ρ j C o (V.length+1) (V ++ More.body a b V.length P) := by
  obtain ⟨x,T,y,d,bt,e,f⟩ := r
  obtain ⟨z,gz,zp⟩ := send edge s.step (C:=(C.guard j y).more T)
    (Fits.more.mpr ⟨Fits.guard.mpr ⟨g.1,e⟩,bt⟩)
  obtain ⟨l,iz⟩ := Fits.more.mp gz
  obtain ⟨gz',yz⟩ := Fits.guard.mp l
  obtain ⟨J,gj,bj,sj⟩ := (payment.succ edge s.step) (C.guard j z) (after_guard g zp)
  have idx : Index W δ.high z J (More.mass P) := ⟨sj,fun _ ht => W.weaken (Fits.guard.mp (gj _ ht)).2 s.hi⟩
  have h := d.push (.bundle ent ⟨val,ne⟩ (W.weaken yz (_root_.trans s.scale.rise s.hi)) idx
    (W.weaken yz (mid s _)) (s.scale.low.floor (W.weaken yz (mid s 0))) s.scale.top) iz
  refine ⟨_,_,_,h,Finset.forall_mem_union.mpr ⟨bt,(Finset.forall_mem_insert ..).mpr ⟨W.valid zp,bj⟩⟩,zp,?_⟩
  rw [←Finset.insert_union]
  exact Finset.forall_mem_union.mpr ⟨f,(Finset.forall_mem_insert ..).mpr ⟨gz',fun _ ht => (Fits.guard.mp (gj _ ht)).1⟩⟩


end

theorem pool_board (edge : W.edge n w u) (s : Setup W k q ρ δ j n) (f : Next.Fund Further.root W k q)
    (h : Pool W D j w α) (r : Grove.Run α m t V) : ∀ C, Extends W D C j w → Board w δ W k q ρ j C m t V := by
  induction r with
  | seed _ l v =>
    intro C g
    refine Board.pool_seed s edge ?_ l g
    intro D e
    obtain ⟨S,a,b,c⟩ := h D e
    exact ⟨S,a,b,c.down v⟩
  | init _ ih => exact fun C g => (ih C g).init s edge g.1
  | next _ u ih => exact fun C g => (ih C g).more s edge g.1 u
  | bundle _ ent val ne _ ih rec =>
    intro C g
    refine (ih C g).pool_bundle s edge g ent val ne (pool_mass edge s.step ?_)
    intro Y hy
    by_cases e : Y = []
    · rw [e,rank_empty];exact pool_zero
    have u := rec _ hy e
    exact fun D a => (u D a).close s edge f a.1 (val _ hy)
  | restart _ p _ l v ih =>
    intro C g
    refine Board.pool_seed s edge ?_ l g
    intro D e
    obtain ⟨S,a,b,c⟩ := (ih D e).close s edge f e.1 p
    exact ⟨S,a,b,c.down v⟩

theorem pool_built (edge : W.edge n w u) (s : Setup W k q ρ δ j n) (f : Next.Fund Further.root W k q)
    (h : Pool W D j w α) (g : Grove.Built α V) : Pool W D j w (R V) := by
  obtain ⟨p,_,_,r⟩ := g
  exact fun C e => (pool_board edge s f h r C e).close s edge f e.1 p

/-- A crown that can be put on every reachable seed can now be used as a
    movable root with its first point still available to later controls. -/
theorem fund_crown {G : Next.Root} (s : Setup W k q ρ δ j n) (f : Next.Fund Further.root W k q)
    (r : ∀ V, 0 < List.length V → Path IBLP.D (V ++ G.body V.length) →
      Grove.Crowned (R V) (V ++ G.body V.length)) : Next.Fund G W j n := by
  intro x z v S V l st low xz _ b p
  have c := r V l p
  generalize V ++ G.body V.length = U at c ⊢
  cases c with
  | close h e valid g path =>
    rw [expand_lim (sound030.ofPath path) (by rw [Grove.crownAt,lead,lastLine];exact Nat.zero_lt_succ _)]
    refine (Further.pool_limit st low b xz _ ?_).mono (Finset.insert_subset_insert _ (Finset.insert_subset (by simp) Finset.subset_union_left))
    intro a y C ay paid i
    rw [Grove.crown_op path]
    exact pool_built ay s f paid (Grove.joint_built path h e valid g (i+1))

def crownRoot : Next.Root where
  body := packet
  nz := by intro u; simp [packet]
  move := by
    intro u n f l
    have h (i : ℕ) (p : 0 < i) : f (u+i) = u+n+i := by rw [l.high _ (by omega)];omega
    simp only [packet,pushLine,List.map_cons,List.map_nil,l.zero,l.one,
      h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),
      h 6 (by decide),h 7 (by decide),h 8 (by decide),h 9 (by decide),h 10 (by decide),
      h 11 (by decide),h 12 (by decide)]

theorem packet_fund (s : Setup W k q ρ δ j n) (f : Next.Fund Further.root W k q) :
    Next.Fund crownRoot W j n := fund_crown s f (fun _ => step_crown)

#print axioms pool_built
#print axioms fund_crown
#print axioms packet_fund
end
end OrdinalBridge.TbmsLower.Higher.Multi.R5Tbms
