import R5TranslateLowInterpret
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateLow
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateVerified
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics
open R5UpperTruth (Frame MemAt EqualTruth Both memAt_iff)
open R5TranslatePool (Diagram AtomRule Maps)
open R5TranslateRows (Decoder succ)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {F : Frame L} {G : L.M} {J : F.Context G}
    {A : AtomRule (inL V)} {Q : Diagram R A} {Y : Obj V}
    {p q x y d w n : N L} {f g v : Obj V} {σ : Env L}
variable {s : Bool} {b i e : N L}
open GapStudy.ThreeSort (Low Full)
open R5UpperChecker (put emit)
local notation "World" => GapStudy.ThreeSort.Env
variable {ρ : World F.B.model} {j : ℕ} {u z : Obj V}

/-- 只检验外部有限公式中实际出现的算术号。 -/
noncomputable def Uses (J : F.Context G) (Q : Diagram R A) : Low → Prop
  | .eq _ _ | .mem _ _ | .elem _ _ => True
  | .rel k _ _ => Realizes J Q k
  | .neg p | .all _ p => Uses J Q p
  | .and p q => Uses J Q p ∧ Uses J Q q

variable (D : Decoder R Q.d Y Q.I) (T : Tags J Q)
include D T in
theorem finite_low (t : Low) (r : Uses J Q t) :
    Interprets J Q (raw R (put t)) (fun ρ => t.eval ρ) := by
  induction t with
  | eq l m => exact Interprets.equal l m
  | mem l m => exact Interprets.member T l m
  | elem l m => exact Interprets.element T l m
  | rel k l m => exact Interprets.relation l m (j:=k) r
  | neg p ih => exact Interprets.negative D (ih r)
  | and p q ih jh => exact Interprets.conjunction D (ih r.1) (jh r.2)
  | all k p ih =>
    cases k
    · exact Interprets.allN D T (ih r)
    exact Interprets.allR D T (ih r)

open GapStudy.RealClock.Syntax (clock order minimum edge atRow cut clock_eval cut_eval edge_eval)
open GapStudy.GapNext.Weak.Syntax (tagGuard packed)

def Projections (J : F.Context G) (Q : Diagram R A) :=
  Realizes J Q Raw.fstIndex ∧ Realizes J Q Raw.sndIndex

def ClockAtoms (J : F.Context G) (Q : Diagram R A) :=
  Realizes J Q Raw.zeroIndex ∧ Realizes J Q Raw.succIndex ∧ Projections J Q

variable {l m : ℕ}
theorem Projections.edge (h : Projections J Q) : Uses J Q (edge j l m) := by
  simp only [GapStudy.RealClock.Syntax.edge,GapStudy.GapNext.Weak.Syntax.ex,GapStudy.GapNext.Strong.Syntax.pair,
    Low.iff,Low.imp,GapStudy.GapNext.Weak.Syntax.alt,packed,Uses,and_self]
  repeat' first | exact h | exact trivial | constructor

theorem Projections.cut (h : Projections J Q) : Uses J Q GapStudy.RealClock.Syntax.cut := by
  simp only [GapStudy.RealClock.Syntax.cut,Low.iff,Low.imp,Uses,h.edge,
    GapStudy.GapNext.Weak.Syntax.ex,GapStudy.GapNext.Strong.Syntax.pair,GapStudy.GapNext.Weak.Syntax.alt,packed,and_self]
  repeat' first | exact h | exact trivial | constructor

theorem Projections.order (h : Projections J Q) : Uses J Q GapStudy.RealClock.Syntax.order := by
  simp only [GapStudy.RealClock.Syntax.order,Low.realEq,Low.iff,Low.imp,Uses,h.edge,GapStudy.GapNext.Weak.Syntax.alt,and_self]

theorem Projections.minimum (h : Projections J Q) : Uses J Q GapStudy.RealClock.Syntax.minimum := by
  simp only [GapStudy.RealClock.Syntax.minimum,GapStudy.GapNext.Weak.Syntax.ex,Low.imp,Uses,h.edge,and_self]

local instance finiteM : Nonempty L.M := ⟨L.numObj⟩
include D T in
theorem clock_read (r : Projections J Q) :
    Interprets J Q (raw R (emit clock)) (fun ρ => clock.eval ρ) :=
  Interprets.conjunction D (finite_low D T _ r.order) (Interprets.allTop D T (finite_low D T _ r.minimum))

include D T in
theorem pre_read (r : ClockAtoms J Q) (a : AtWorld J R e (pre R) n σ v ρ)
    (i : Q.I (code R e (pre R)) n.val σ f) :
    Graph.Entry (inL V) F.t f v ↔ ρ.n 0=F.B.ground.zero ∧ ρ.n 1=F.B.ground.one ∧
      GapStudy.RealClock.Clock F.B.ground (ρ.f 0) (ρ.f 1) := by
  have t := Interprets.conjunction D (finite_low D T tagGuard ⟨r.1,r.2.1⟩) (clock_read D T r.2.2) a i
  refine t.trans ?_
  simp only [GapStudy.GapNext.Weak.Syntax.tags F.B.ground]
  exact ⟨fun ⟨⟨x,y⟩,c⟩ => ⟨x,y,(clock_eval F.B.ground ρ x y).mp c⟩,
    fun ⟨x,y,c⟩ => ⟨⟨x,y⟩,(clock_eval F.B.ground ρ x y).mpr c⟩⟩
end
end R5TranslateLow
