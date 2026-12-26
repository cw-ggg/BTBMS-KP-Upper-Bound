import R5AdmissibleSemanticsTruth

/-! 实数域、族域与配对沿用 KPLevels.Scene。每次只把严格过去作为新参数。 -/
namespace R5AdmissibleSemantics
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef GapStudy.ThreeSort
noncomputable section
variable {U X : Type} {V : Relation U} {Γ : Set (X → U)}
  {l m n : X → U} {A f p d r G i g : U} [Nonempty U] (B : Scene V)

def core : Core V := ⟨B.kp,B.H.omega,B.H.least⟩

def Prior (d r i g G : U) := ∀z, Mem V z G ↔ B.prior d r i g z

theorem prior_def (d r : U) (hi : Term Γ l) (hg : Term Γ m) (hG : Term Γ n) :
    Def V Γ (fun z => Prior B d r (l z) (m z) (n z)) := by
  have h : Def V Γ (fun z => Sub V (n z) B.D ∧ ∀y, Mem V y B.D →
      (Mem V y (n z) ↔ B.BeforeData d r (l z) (m z) y)) := by
    unfold Scene.BeforeData;kp_form
  refine h.congr fun z => ?_
  constructor
  · exact fun ⟨s,q⟩ y => ⟨fun w => ⟨s _ w,(q _ (s _ w)).mp w⟩,fun w => (q _ w.1).mpr w.2⟩
  intro h
  exact ⟨fun _ w => ((h _).mp w).1,fun _ w => (h _).trans (and_iff_right w)⟩

theorem prior_exists (d r i g : U) : ∃G, Prior B d r i g G :=
  B.kp.separate B.D (P:=B.BeforeData d r i g) (by unfold Scene.BeforeData;kp_form)

def Ask (d r A f p i x g : U) := ∃G, Prior B d r i g G ∧ ReadAt V A f p G i x

theorem ask_iff (h : Prior B d r i g G) (A f p x : U) :
    Ask B d r A f p i x g ↔ ReadAt V A f p G i x := by
  constructor
  · rintro ⟨H,k,q⟩
    obtain rfl := B.kp.facts.ext H G fun z => (k z).trans (h z).symm
    exact q
  exact fun q => ⟨G,h,q⟩

def codeRule (d r A f p : U) : Rule V d r B.D where
  op := Ask B d r A f p
  delta := by
    intro Y Δ l m n i x g
    have h := read_delta (core B) A f p (Term.snd Δ id) (i.fst id) (x.fst id)
    have k := E1.bounded (prior_def B d r (i.fst id) (g.fst id) (.snd _ _))
    refine ⟨E1.exists' B.kp (k.and B.kp h.1),?_⟩
    have neg : E1 V Δ (fun z => ∃G, Prior B d r (l z) (n z) G ∧
        ¬ReadAt V A f p G (l z) (m z)) := E1.exists' B.kp (k.and B.kp h.2)
    refine neg.congr fun z => ?_
    constructor
    · rintro ⟨G,w,v⟩ q
      exact v ((ask_iff B w _ _ _ _).mp q)
    intro q
    obtain ⟨G,w⟩ := prior_exists B d r (l z) (n z)
    exact ⟨G,w,fun v => q ⟨G,w,v⟩⟩
  past := by
    intro i x g h _ _ e
    have u : B.prior d r i g=B.prior d r i h := by unfold Scene.prior;rw [B.before_same d r e]
    unfold Ask Prior;rw [u]

/-- f、p 均量化于模型本身。逻辑原子与各量词须已翻译到纯隶属语言。
在 I 外不写任何行，因此不会在历史中混入额外的边。 -/
theorem internal_scheme (I E : B.model.F) (clock : GapStudy.RealClock.Clock B.ground I E)
    (A f p : U) :
    ∃ F : B.model.F,
      (∀z, B.model.upper z F → ∃j, B.model.upper j I ∧ ∃x, B.ground.pair j x=z) ∧
      ∀i, B.model.upper i I → ∃G, GapStudy.RealClock.Restricts B.ground I E F i G ∧
        ∀x, B.ground.edge F i x ↔ ReadAt V A f p G.val i.val x.val := by
  obtain ⟨r,t,b,v,e,k⟩ := B.ranked_clock I E clock
  obtain ⟨g,q⟩ := (codeRule B I.val r A f p).solve B.kp e k
  obtain ⟨F,h⟩ := B.table I g
  refine ⟨F,?_,?_⟩
  · intro z m
    obtain ⟨j,n,x,u,_⟩ := (h _).mp m
    exact ⟨j,n,x,u⟩
  intro i m
  obtain ⟨G,s,l⟩ := B.prior_table I E F i g v h
  refine ⟨G,s,fun x => ?_⟩
  have edge : B.ground.edge F i x ↔ Graph.Entry V g i.val x.val := by
    refine (h _).trans ?_
    constructor
    · rintro ⟨y,_,z,u,w⟩
      obtain ⟨rfl,rfl⟩ := B.ground.pair_eq u.symm
      exact w
    exact fun w => ⟨_,m,_,rfl,w⟩
  exact edge.trans ((q _ m _ x.property).trans (ask_iff B (d:=I.val) (r:=r) (i:=i.val)
    (g:=g) (G:=G.val) l A f p x.val))

include B in
/-- 概括不必构造第三类的幂集。 -/
theorem comprehend (A f p G i b : U) :
    ∃ w, Sub V w b ∧ ∀x, Mem V x b → (Mem V x w ↔ ReadAt V A f p G i x) := by
  obtain ⟨w,e⟩ := D1.apart B.kp (read_delta (core B) A f p (.const G) (.const i) ident) b
  exact ⟨w,fun _ h => ((e _).mp h).1,fun _ h => (e _).trans (and_iff_right h)⟩

theorem both_sorts (A f p G i : U) :
    (∃ w : B.model.R, ∀x, B.model.lower x w ↔ ReadAt V A f p G i x.val) ∧
    (∃ w : B.model.F, ∀x, B.model.upper x w ↔ ReadAt V A f p G i x.val) := by
  obtain ⟨u,l,q⟩ := comprehend B A f p G i B.H.omega
  obtain ⟨v,m,t⟩ := comprehend B A f p G i B.D
  exact ⟨⟨⟨u,(B.reals _).mpr l⟩,fun x => q _ ((B.H.numbers _).mp x.property)⟩,
    ⟨⟨v,m⟩,fun x => t _ x.property⟩⟩

def allR : B.model.F := ⟨B.D,fun _ h => h⟩

/-- 将指定全实数良序显式编码为一个家族参数。 -/
theorem designated (L : Constructible Truth.checks V) :
    ∃W, GapStudy.RealClock.Clock B.ground (allR B) W := by
  obtain ⟨r,lin,least⟩ := B.kp.wellorder L B.D
  obtain ⟨W,h⟩ := B.table (allR B) r
  have e (i j : B.model.R) : B.ground.edge W i j ↔ Graph.Entry V r i.val j.val := by
    refine (h _).trans ?_
    constructor
    · rintro ⟨_,_,_,p,q⟩
      obtain ⟨rfl,rfl⟩ := B.ground.pair_eq p.symm
      exact q
    exact fun q => ⟨i,i.property,j,rfl,q⟩
  refine ⟨W,fun i _ h => lin.irrefl _ i.property ((e _ _).mp h),?_,?_,?_⟩
  · exact fun i j k a b c l m => (e i k).mpr (lin.trans _ _ _ a b c ((e i j).mp l) ((e j k).mp m))
  · intro i j a b
    exact (lin.total _ _ a b).imp (e i j).mpr (fun z => z.imp Subtype.ext (e j i).mpr)
  rintro Z ⟨i,m,n⟩
  obtain ⟨x,q,s,u⟩ := least Z.val ⟨i.val,m,n⟩
  exact ⟨⟨x,q⟩,q,s,fun j l a b => u j.val l b ((e _ _).mp a)⟩

end
end R5AdmissibleSemantics
