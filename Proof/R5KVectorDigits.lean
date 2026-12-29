import R5KVectorStage

/-! Conversion between set graphs and arithmetic codes on an internal initial segment.
The relation is the eliminated test interpretation for the given head. -/
namespace R5KVector
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function BoundedDef GapStudy.Separation
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {Γ : Set (X → U)}
    {F G I : X → U} {n a f : U}

theorem make_vec [Nonempty U] (M : KP V) {P : U → U → Prop} (d : Binary V P)
    (t : TotalOn V n P) (s : SingleOn V n P) (u : ∀ i x, Mem V i n → P i x → Mem V x a) :
    ∃ f, Vec V a n f ∧ GraphOf V n P f := by
  obtain ⟨g,w⟩ := M.graph d t s
  obtain ⟨f,c,q⟩ := M.clean n a g
  have e : GraphOf V n P f := by
    intro i x
    rw [q,w]
    exact ⟨fun h => h.2.2,fun h => ⟨h.1,u _ _ h.1 h.2,h⟩⟩
  refine ⟨f,⟨⟨c,?_⟩,fun _ _ p => ((q _ _).mp p).2.1⟩,e⟩
  intro i l
  obtain ⟨x,p⟩ := t i l
  exact ⟨x,(e _ _).mpr ⟨l,p⟩,fun _ h => s l ((e _ _).mp h).2 p⟩

theorem less (H : HeadData V) (i j : Num V) :
    Eliminate.relation H lessIndex i j ↔ Mem V i.val j.val := by
  rw [Eliminate.relation,BareRun.correct (BareRun.canonical H),BareRun.order]
  rfl

theorem test_graph (H : HeadData V) (t : ℕ) :
    ∃ g, ∀ x y : Num V, Graph.Entry V g x.val y.val ↔ Eliminate.relation H t x y := by
  obtain ⟨g,u⟩ := TestGraphs.relation H.model (BareRun.formula t) (NatPlus.wObj H)
  refine ⟨g.val,fun x y => ?_⟩
  refine (Image.entry_part H g (OldInduction.old H x) (OldInduction.old H y)).symm.trans ((u _ _).trans ?_)
  exact and_iff_right (NatPlus.mem H x) |>.trans (and_iff_right (NatPlus.mem H y))

structure Digits (R : Raw (Eliminate.relation H)) where
  left : U
  right : U
  lookup : U
  fst : ∀ x y : Num V, Graph.Entry V left x.val y.val ↔ y = R.left x
  snd : ∀ x y : Num V, Graph.Entry V right x.val y.val ↔ y = R.right x
  read : ∀ x y : Num V, Graph.Entry V lookup x.val y.val ↔ y = R.lookup x

theorem digits (R : Raw (Eliminate.relation H)) : Nonempty (Digits R) := by
  obtain ⟨l,p⟩ := test_graph H Raw.fstIndex
  obtain ⟨r,q⟩ := test_graph H Raw.sndIndex
  obtain ⟨w,t⟩ := test_graph H Raw.lookupIndex
  exact ⟨l,r,w,fun _ _ => (p _ _).trans (R.fst_graph _ _),
    fun _ _ => (q _ _).trans (R.snd_graph _ _),fun _ _ => (t _ _).trans (R.lookup_graph _ _)⟩

namespace Digits
variable {R : Raw (Eliminate.relation H)} (B : Digits R)

def At (c i x : U) := ∃ p, Mem V p H.omega ∧ Graph.Entry V B.left p c ∧
  Graph.Entry V B.right p i ∧ Graph.Entry V B.lookup p x

theorem check_At [Nonempty U] (l : Term Γ F) (r : Term Γ I) (t : Term Γ G) :
    Def V Γ (fun z => B.At (F z) (I z) (G z)) := by unfold At; kp_form

theorem at_iff (c i x : Num V) :
    B.At c.val i.val x.val ↔ x = R.lookup (R.pair c i) := by
  constructor
  · rintro ⟨p,m,u,v,w⟩
    let y : Num V := ⟨p,(H.numbers _).mpr m⟩
    rw [(B.fst y c).mp u,(B.snd y i).mp v,R.pair_unpair]
    exact (B.read y _).mp w
  intro e
  exact ⟨_,(H.numbers _).mp (R.pair c i).property,(B.fst _ _).mpr (R.left_pair _ _).symm,
    (B.snd _ _).mpr (R.right_pair _ _).symm,(B.read _ _).mpr e⟩

variable [Nonempty U]

def Captures (f n c : U) := ∀ i, Mem V i n → ∀ x, Mem V x H.omega →
  Graph.Entry V f i x → B.At c i x

theorem check_Captures (u : Term Γ F) (v : Term Γ I) (l : Term Γ G) :
    Def V Γ (fun z => B.Captures (F z) (I z) (G z)) := by
  unfold Captures At
  kp_form

theorem encode (M : KP V) (k : Num V) (p : Vec V H.omega k.val f) :
    ∃ c, Mem V c H.omega ∧ B.Captures f k.val c := by
  let Q := fun n => Upto V k.val n → ∃ c, Mem V c H.omega ∧ B.Captures f n c
  have d : Def V {id} Q := by
    unfold Q
    kp_form
    apply B.check_Captures <;> kp_form
  have o := M.omega_ord H.least
  have k0 := PairLex.member_ord o ((H.numbers _).mp k.property)
  refine M.nat_induct H.least (.small d) ?_ ?_ _ ((H.numbers _).mp k.property) (.inr rfl)
  · intro i l _
    exact ⟨_,(H.numbers _).mp R.zero.property,fun _ m => (l _ m).elim⟩
  intro i l ih j s u
  have ik := u.sub k0 ((s i).mpr (.inr rfl))
  obtain ⟨c,v,a⟩ := ih (.inl ik)
  obtain ⟨x,w,h⟩ := p.read ik
  let z : Num V := ⟨c,(H.numbers _).mpr v⟩
  let t : Num V := ⟨i,(H.numbers _).mpr l⟩
  let y : Num V := ⟨x,(H.numbers _).mpr w⟩
  obtain ⟨b,e,q⟩ := R.append z t y
  refine ⟨b.val,(H.numbers _).mp b.property,?_⟩
  intro m r g g0 g1
  rcases (s _).mp r with r|rfl
  · let m' : Num V := ⟨m,(H.numbers _).mpr (o.1 _ l _ r)⟩
    let g' : Num V := ⟨g,(H.numbers _).mpr g0⟩
    exact (B.at_iff b m' g').mpr (((B.at_iff z m' g').mp (a m r g g0 g1)).trans
      (q m' ((less H m' t).mpr r)).symm)
  obtain rfl := p.1.single h g1
  exact (B.at_iff b t y).mpr e.symm

theorem decode (M : KP V) (k c : Num V) :
    ∃ f, Vec V H.omega k.val f ∧ B.Captures f k.val c.val := by
  let P := fun i x => Mem V x H.omega ∧ B.At c.val i x
  have d : Binary V P := E1.bounded ((Def.mem (.snd _ _) (.const H.omega)).and
    (B.check_At (.const _) (ident.fst id) (.snd _ _)))
  have num (i) (l : Mem V i k.val) : NatObj V i :=
    (H.numbers _).mpr ((M.omega_ord H.least).1 _ ((H.numbers _).mp k.property) _ l)
  have t : TotalOn V k.val P := by
    intro i l
    let j : Num V := ⟨i,num i l⟩
    exact ⟨_,(H.numbers _).mp (R.lookup (R.pair c j)).property,(B.at_iff c j _).mpr rfl⟩
  have s : SingleOn V k.val P := by
    intro i l x y p q
    let j : Num V := ⟨i,num i l⟩
    have u := (B.at_iff c j ⟨x,(H.numbers _).mpr p.1⟩).mp p.2
    have v := (B.at_iff c j ⟨y,(H.numbers _).mpr q.1⟩).mp q.2
    exact congrArg Subtype.val (u.trans v.symm)
  obtain ⟨f,u,w⟩ := make_vec M d t s (fun _ _ _ h => h.1)
  exact ⟨f,u,fun _ _ _ _ e => ((w _ _).mp e).2.2⟩

omit [Nonempty U] in
theorem reads {k c : Num V} (p : Vec V H.omega k.val f) (h : B.Captures f k.val c.val)
    (i : Num V) (l : Eliminate.relation H lessIndex i k) :
    Graph.Entry V f i.val (R.lookup (R.pair c i)).val := by
  have m := (less H _ _).mp l
  obtain ⟨x,u,e⟩ := p.read m
  have t := (B.at_iff c i ⟨x,(H.numbers _).mpr u⟩).mp (h _ m _ u e)
  rw [←t]
  exact e

end Digits

theorem code_vec [Nonempty U] (M : KP V) (R : Raw (Eliminate.relation H))
    (k : Num V) (p : Vec V H.omega k.val f) : ∃ c : Num V, ∀ i : Num V,
      Mem V i.val k.val → Graph.Entry V f i.val (R.lookup (R.pair c i)).val := by
  obtain ⟨B⟩ := digits R
  obtain ⟨c,u,h⟩ := B.encode M k p
  exact ⟨⟨c,(H.numbers _).mpr u⟩,fun i l => B.reads (c:=⟨c,(H.numbers _).mpr u⟩) p h i
    ((less H i k).mpr l)⟩

theorem vec_code [Nonempty U] (M : KP V) (R : Raw (Eliminate.relation H))
    (k c : Num V) : ∃ f, Vec V H.omega k.val f ∧ ∀ i : Num V,
      Mem V i.val k.val → Graph.Entry V f i.val (R.lookup (R.pair c i)).val := by
  obtain ⟨B⟩ := digits R
  obtain ⟨f,p,h⟩ := B.decode M k c
  exact ⟨f,p,fun i l => B.reads p h i ((less H i k).mpr l)⟩

end
end R5KVector
