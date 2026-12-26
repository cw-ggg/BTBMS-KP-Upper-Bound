import R5UpperTranslation

/-! 同一层中的全体内部良构节点，以及按其内部自然数递归的集合图。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5TranslatePool
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef Parse
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} (L : Layer V)

structure Pool (d : Obj V) : Prop where
  spec : ∀f, Mem (inL V) f d ↔ ∃n, Well (inL V) f n
  inside : Sub (inL V) d L.c

theorem pool : ∃d, Pool L d := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  let H := L.H.innerCore
  have w : Mem (inL V) H.omega L.c := L.numObj.property
  obtain ⟨d,h⟩ := H.kp.separate L.c (H.read_plain w)
  refine ⟨d,fun f => ?_,fun f m => ((h f).mp m).1⟩
  rw [h]
  constructor
  · rintro ⟨_,x,n,rfl,p⟩
    exact ⟨_,(H.passage L.trans w).well_up p⟩
  rintro ⟨n,p⟩
  obtain ⟨x,y,rfl,rfl,q⟩ := H.syntax_closed L.trans w L.checked_in_L.1 p
  exact ⟨x.property,x,y,rfl,q⟩

variable {L} {d f n : Obj V}

theorem Pool.tree (q : Pool L d) : Tree (inL V) d := by
  intro f m
  obtain ⟨n,_,s,u,t⟩ := (q.spec f).mp m
  apply (t _ u).mono
  intro x r
  obtain ⟨k,_,_,b⟩ := t x r
  exact (q.spec x).mpr ⟨k,b.arity,s,r,t⟩

theorem Pool.child (q : Pool L d) (a : Well (inL V) f n) : Parse.Child (inL V) d n f :=
  ⟨(q.spec f).mpr ⟨n,a⟩,a.1⟩

theorem Pool.arg (q : Pool L d) (a : Well (inL V) f n) :
    ∃ b, Mem (inL V) b L.c ∧ Graph.Pair (inL V) f n b := by
  obtain ⟨b,⟨s,t,u,v,p⟩⟩ := a.1
  have h := q.inside _ (q.child a).1
  exact ⟨b,L.trans _ (L.trans _ h _ ((p t).mpr (.inr rfl))) _ ((v b).mpr (.inr rfl)),s,t,u,v,p⟩

section
variable {T : Relation U} (H : Core T)

/-- 在原 ω 上以隶属作递归次序，以恒等图作秩。 -/
theorem ranked : ∃r g, Rank T H.omega r H.omega g ∧
    ∀i j, Mem T i H.omega → Mem T j H.omega → (Graph.Entry T r i j ↔ Mem T i j) := by
  obtain ⟨r,l⟩ := H.kp.relation H.omega H.omega (R:=fun x y => Mem T x y)
    (D1.bounded (by kp_form))
  obtain ⟨a,b⟩ := H.kp.relation H.omega H.omega (R:=fun x y => x=y) (D1.bounded (by kp_form))
  obtain ⟨g,c,e⟩ := H.kp.clean H.omega H.omega a
  have v (x y) : Graph.Entry T g x y ↔ Mem T x H.omega ∧ x=y := by
    rw [e,b]
    exact ⟨fun k => ⟨k.1,k.2.2.2.2⟩,by rintro ⟨m,rfl⟩; exact ⟨m,m,m,m,rfl⟩⟩
  have w (i j) (m : Mem T i H.omega) (n : Mem T j H.omega) :
      Graph.Entry T r i j ↔ Mem T i j := by rw [l,and_iff_right m,and_iff_right n]
  refine ⟨r,g,⟨H.ord,⟨⟨c,?_⟩,?_⟩,?_⟩,w⟩
  · exact fun i m => ⟨i,(v _ _).mpr ⟨m,rfl⟩,fun _ t => ((v _ _).mp t).2.symm⟩
  · intro i
    constructor
    · exact fun m => ⟨i,(v _ _).mpr ⟨m,rfl⟩⟩
    rintro ⟨x,k⟩
    obtain ⟨m,rfl⟩ := (v _ _).mp k
    exact m
  intro i j x y a b
  obtain ⟨m,rfl⟩ := (v _ _).mp a
  obtain ⟨n,rfl⟩ := (v _ _).mp b
  exact ⟨Iff.rfl,w _ _ m n⟩

theorem recurse (c : U) (op : U → U → U → Prop)
    (bounded : ∀ {X : Type} {Γ : Set (X → U)} {i x g : X → U}, Term Γ i → Term Γ x →
      Term Γ g → Def T Γ (fun z => op (i z) (x z) (g z)))
    (past : ∀ ⦃i x g h⦄, Mem T i H.omega → Mem T x c →
      (∀j, Mem T j H.omega → Mem T j i → ∀y, Mem T y c →
        (Graph.Entry T g j y ↔ Graph.Entry T h j y)) → (op i x g ↔ op i x h)) :
    ∃g, ∀i, Mem T i H.omega → ∀x, Mem T x c → (Graph.Entry T g i x ↔ op i x g) := by
  obtain ⟨r,f,k,a⟩ := ranked H
  let p : Recursor T H.omega r c := ⟨op,bounded,fun _ _ _ _ m n b =>
    past m n (fun j u v => b j u ((a _ _ u m).mpr v))⟩
  exact p.solve H.kp (R5AdmissibleRoot.rank_linear H.kp k) k
end
end
end R5TranslatePool
