import R5TranslateCombinedEvalSetup

/-! 同一图上的算术、逻辑和六个固定分型叶。只在真实低型行索取查询证书。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateCombined.Eval
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5AdmissibleSemantics
open R5TranslateSymbols (ruleFor)
open R5TranslatePool (entries)
open R5TranslateProgram (DiagramFor I)
open R5TranslateNumber (Certificate Laws MatrixRead)
open R5TranslateLeaves (Body Y)
open R5TranslateVerified (Number Matrix Plain)
open R5TranslateRows (ValidAt Axioms Read Inputs initial)
open R5UpperChecker (checker)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    {F : R5UpperTruth.Frame L} {G : L.M} {K : F.Context G}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)} {C : Machine.Parts checker}
    {h d i b n : N L} {r T S q g : Obj V} {flag : Bool} {W : DiagramFor K R (entries L r) h d}
    {σ : Env L}

def RawLaws (R : RawModel (E L)) (C : Machine.Parts checker) :=
  ∀ {c}, Plain R c → ∀ d, Laws R C c d

structure Pending (K : F.Context G) {R : RawModel (E L)} {r : Obj V} {h d : N L}
    (W : DiagramFor K R (entries L r) h d) (i n : N L) (σ : Env L) (g : Obj V) : Prop
    extends Site K W i n σ g where
  raw : Line R h i (slot R h i)
  logic : ¬R5TranslateLogic.Logic R (slot R h i)
  six : ¬R5TranslateSorts.Six R (stmt R h i)
  number : ¬Number R (slot R h i)
  prop : ¬PropAx (inL V) n.val g
  known : ¬K.Leaf n.val g
  logical : ¬R5TruthLogic.Logical (inL V) n.val g
  other : R5TranslateSorts.Other R (slot R h i)
  low : Low R (slot R h i)

def Requests (K : F.Context G) {R : RawModel (E L)} {r : Obj V} {h d : N L}
    (W : DiagramFor K R (entries L r) h d) :=
  ∀ i n σ g, Pending K W i n σ g → Query K W (slot R h i) n σ

variable (a : Setup K R C h b r flag d W T S q)
include a

theorem Setup.rules :
    let A := ruleFor K R (entries L r) d (R.right (R.right h))
    R5TranslateLogic.Uniform L A K.n ∧ R5TranslateShifts.Templates A K.n ∧
    R5TranslatePool.Single A ∧ R5TranslatePool.Supplies A K.n L :=
  ⟨R5TranslateLogic.uniform a.agreed (R5TranslateLogic.entries_uniform a.routing.inside a.routing.one),
    R5TranslateShifts.rule_templates K a.agreed a.routing.rules.1,a.placed.view.single,
    R5TranslateSymbols.totalFor K R _ a.routing.rules.2.2 _ _⟩

theorem Setup.matrix (m : i<R.S (top R h)) (z : Matrix R (Y R (slot R h i)) (Body R (slot R h i))) :
    MatrixRead K W (Y R (slot R h i)) (Body R (slot R h i)) := by
  have v := a.placed.view
  apply matrix_by (C:=C) v.decode v.tags z
  intro k y _
  exact v.covered _ (v.within i m _ (.inr (.inr (.inr (.inr (.inl rfl))))) k y)

theorem Setup.certificate (law : RawLaws R C) (m : i<R.S (top R h)) (v : Number R (slot R h i)) :
    Certificate K W C (slot R h i) := by
  apply R5TranslateNumber.extract v
  apply a.placed.view.needs m
  exact ⟨fun _ _ _ p _ _ => law p _,fun z _ => .inl (a.matrix m z)⟩

theorem Setup.number (law : RawLaws R C) (m : i<R.S (top R h)) (v : Number R (slot R h i))
    (u : I K W (stmt R h i) n.val σ g) : TrueLine (inL V) F.c F.d F.t K.v n.val g :=
  (a.placed.view.deliver (a.certificate law m v) u).2.2.1

theorem Setup.dispatch (law : RawLaws R C) (v : Site K W i n σ g) :
    TrueLine (inL V) F.c F.d F.t K.v n.val g ∨ Pending K W i n σ g := by
  have wf := a.placed.decode.well v.image
  have ok := (accepted C h).mp a.head
  have row := line ok v.pos
  by_cases p : PropAx (inL V) n.val g
  · letI : Nonempty (Obj V) := ⟨K.v⟩
    exact .inl (prop_valid L.H.innerCore F.row p)
  by_cases l : K.Leaf n.val g
  · exact .inl (K.leaf l wf)
  by_cases t : R5TruthLogic.Logical (inL V) n.val g
  · exact .inl (R5TranslateLogic.valid K _ _ t wf)
  have nl : ¬R5TranslateLogic.Logic R (slot R h i) := fun e => t
    (R5TranslateLogic.logical a.rules.2.2.1 a.rules.1 v.image.1 a.placed.view.decode e v.image.2)
  by_cases s : R5TranslateSorts.Six R (stmt R h i)
  · exact .inl (six_true a.placed.view.decode a.agreed a.placed.graphs s v.image.2)
  by_cases k : Number R (slot R h i)
  · exact .inl (a.number law v.pos k v.image)
  obtain ⟨o,z⟩ := ((((split ok v.pos).mp v.leaf).resolve_left nl).resolve_left s).resolve_left k
  exact .inr ⟨v,row,nl,s,k,p,l,t,o,z⟩

theorem Setup.valid (law : RawLaws R C) (u : Requests K W) : ValidAt K (Images K W) := by
  rintro _ g ⟨n,i,σ,rfl,v⟩ _
  rcases a.dispatch law v with t|t
  · exact t
  exact query_true a.placed.view.decode (R5TranslateLow.tags a.agreed _ W) v.image (u i n σ g t)

theorem Setup.axioms (law : RawLaws R C) (u : Requests K W) :
    Axioms R h (Limit K R h) (I K W) (fun m g => K.Leaf m g ∨ Images K W m g) ∧
    ValidAt K (Images K W) := ⟨R5TranslateCombined.axioms K W,a.valid law u⟩

theorem Setup.row_true (law : RawLaws R C) (u : Requests K W) (v : Site K W i n σ g) :
    Read R W.d T (stmt R h i) n g ∧ Read R W.d S (stmt R h i) n g ∧ Well (inL V) g n.val ∧
      TrueLine (inL V) F.c F.d F.t K.v n.val g := by
  have wf := a.placed.decode.well v.image
  exact ⟨(a.placed.view.decode.read _ _ _).mpr ⟨σ,v.image.2⟩,
    (a.placed.decode.read _ _ _).mpr ⟨σ,v.image⟩,wf,a.valid law u _ _ ⟨n,i,σ,rfl,v⟩ wf⟩

theorem Setup.inputs (law : RawLaws R C) (u : Requests K W) :
    Inputs K R h (Images K W) W.d S (I K W) (initial K) q ∧ ValidAt K (Images K W) ∧
    ∃ f, K.End f ∧ Well (inL V) f K.n ∧ R5TranslateRows.Local K (R5TranslateRows.width K R).val q f := by
  obtain ⟨f,e,w⟩ := K.has_end
  have c := a.axioms law u
  exact ⟨⟨a.placed.decode,a.placed.shifts,a.placed.expand _,c.1,a.placed.last.ordinary⟩,c.2,f,e,w,
    R5TranslateImp.bridge K R (withFuel C) a.placed.edges a.placed.graphs a.placed.last e⟩

theorem Setup.reject (law : RawLaws R C) (u : Requests K W) :
    ¬∃ X, Mem (inL V) X F.B.D.val ∧ K.Describes X := by
  obtain ⟨x,y,_,z,v,w⟩ := a.inputs law u
  exact R5TranslateRows.reject ((checks R h).mp a.head).1.1 x y z v w
end
end R5TranslateCombined.Eval
