import R5TruthArithmeticRecord
set_option autoImplicit false
namespace R5TruthArithmetic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth Formula
open R5AdmissibleModel R5AdmissibleSemantics R5UpperTruth OrdinalBridge
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} (A : R5UpperTruth.Frame L)

variable {G : L.M} (J : A.Context G) {f : Obj V}

/-- 不预设追加对象是实数。从真体的第一个合取项提取这个事实。 -/
theorem end_iff (e : J.End f) : Graph.Entry (inL V) A.t f J.v ↔
    ¬∃X, Mem (inL V) X A.B.D.val ∧ J.Describes X := by
  obtain ⟨q,r,m,h,k,s,b⟩ := e
  let H := L.H.innerCore
  obtain ⟨j,u,l⟩ := kp_finite_succ H J.fin
  obtain rfl : j=m := H.ext _ _ fun x => (u x).trans (s x).symm
  have a := interpret H A.row b l (next_slots s J.slots 5)
  have wq := kp_well_ex H J.fin k s a.1
  have wf := kp_well_not H J.fin h wq
  have t := (fits_iff A.row J.mv).mpr J.len
  have neg : Graph.Entry (inL V) A.t f J.v ↔ ¬Graph.Entry (inL V) A.t q J.v :=
    node_iff H A.row h wf J.mv t
  have ex : Graph.Entry (inL V) A.t q J.v ↔ SomeValue (inL V) A.c A.d A.t r J.v :=
    node_iff H A.row k wq J.mv t
  rw [neg,ex]
  apply not_congr
  constructor
  · rintro ⟨X,v,mx,mv,ap,g⟩
    let x : A.C := ⟨X,mx⟩
    have p := (a.2 v mv (kp_push_length H A.row mv J.len s ap) _
      (J.fit.kp_next H 5 x J.len ap)).mp g
    rw [EdgeCode.Sat,R5UpperTruth.body_real,update_self,update_of_ne (by decide : 1≠5)] at p
    have rx : Mem (inL V) X A.B.D.val := by rw [← J.reals]; exact p.1
    exact ⟨X,rx,(J.reads s b rx mv ap).mp g⟩
  rintro ⟨X,rx,g⟩
  have mx := A.trans _ (A.inside A.B.D) _ rx
  obtain ⟨v,mv,ap⟩ := A.row.1.2.2 J.v J.mv X mx
  exact ⟨X,v,mx,mv,ap,(J.reads s b rx mv ap).mpr g⟩

theorem path_of_trace {edge : N L → N L → Prop} {X : Obj V}
    (m : Mem (inL V) X A.B.D.val) (t : J.Describes X)
    (r : ∀y x : N L, Graph.Entry (inL V) G.val y.val x.val → edge y x) :
    OmegaY.PTO.Gap.Descent.Path (test L) edge (Reduct.read L.source X) := by
  have rx : RealObj L.source X := (A.shared _).mp m
  intro i
  obtain ⟨x,mx,d,u,j,mj,y,my,s,b,e⟩ := t _ i.property
  let a : N L := ⟨x,mx⟩
  let v : N L := ⟨j,mj⟩
  let c : N L := ⟨y,my⟩
  refine ⟨a,(J.at_digit rx i a).mpr d,?_,v,c,?_,(J.at_digit rx v c).mpr b,r c a e⟩
  · intro z k
    exact Subtype.ext (u _ z.property ((J.at_digit rx i z).mp k))
  apply (succ_real _ _).mpr
  have q := successor i ((kit L).S i) ((succ_real _ _).mpr rfl)
  exact Subtype.ext (L.H.innerCore.ext _ _ fun z => (s z).trans (q z).symm)

variable {c : R5AdmissibleRoot.Checker} (B : R5UpperKB.Machine.Parts c)

theorem record_end (h : N L) {ρ : ℕ → N L} (m : SameHead h ρ)
    (r : ∀y x : N L, Graph.Entry (inL V) G.val y.val x.val ↔ ∃t, R5UpperKB.Record L B h y x t)
    (e : J.End f) (η : ℕ → N L → Prop) :
    Graph.Entry (inL V) A.t f J.v ↔ (descending (fuel B)).neg.Real (test L) (Reals L.source) ρ η := by
  rw [end_iff A J e,Real,descent_real B h m]
  apply not_congr
  constructor
  · rintro ⟨X,mx,t⟩
    exact ⟨_,⟨X,(A.shared _).mp mx,rfl⟩,path_of_trace A J mx t (fun i j => (r i j).mp)⟩
  rintro ⟨_,k,t⟩
  exact J.trace_of_path k t (fun i j => (r i j).mpr)
end
end R5TruthArithmetic
