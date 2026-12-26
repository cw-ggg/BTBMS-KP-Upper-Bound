import R5TranslateCombinedCaValues
import R5TranslateCombinedClockValues

/-! 直接在制表燃料的剩余行上分发三个分支。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5TranslateCombined.Eval
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics R5TranslateLow
open R5TranslateRows (Decoder succ)
open R5TranslateVerified (dep Con Rel ga)
open R5TranslatePool (Diagram AtomRule)
open R5UpperTruth (memAt_iff)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {F : R5UpperTruth.Frame L} {G : L.M} {K : F.Context G}
    {A : AtomRule (inL V)} {Q : Diagram R A} {Y : Obj V}
    {p q e b n : N L} {f g v : Obj V} {σ : Env L}
open R5TranslatePool (entries)
open R5TranslateProgram (DiagramFor)
open R5TranslateRec (matrixCode)
open R5TranslateEval (P)
open R5AdmissibleDomain (PerSeed)
variable {h d i : N L} {r T S t : Obj V} {flag : Bool} {W : DiagramFor K R (entries L r) h d}

/-- 每行只需选择一个适用分支。 -/
def AtRow (K : F.Context G) (Q : Diagram R A) (u n : N L) (σ : Env L) :=
  let x := matrixCode R u
  (∃ k, CA R k x (R.left u) ∧ CaAt K Q k x n σ) ∨
    Clock R x (R.left u) ∧ ClockAt K Q x n σ

theorem Pending.choose (v : Pending K W i n σ g)
    (ca : ∀ k, CA R k (matrixCode R (slot R h i)) (stmt R h i) →
      CaAt K W k (matrixCode R (slot R h i)) n σ)
    (clock : Clock R (matrixCode R (slot R h i)) (stmt R h i) →
      ClockAt K W (matrixCode R (slot R h i)) n σ) : AtRow K W (slot R h i) n σ := by
  rcases v.low with j|j|j
  · exact .inl ⟨.num,j,ca _ j⟩
  · exact .inl ⟨.real,j,ca _ j⟩
  exact .inr ⟨j,clock j⟩

variable (a : Setup K R P h b r flag d W T S t)
include a in
theorem Setup.row_at (v : Site K W i n σ g) (u : AtRow K W (slot R h i) n σ) :
    TrueLine (inL V) F.c F.d F.t K.v n.val g := by
  have D := a.placed.view.decode
  have tags := R5TranslateLow.tags a.agreed _ W
  rcases u with ⟨k,j,w⟩|⟨j,w⟩
  · exact ca_at D tags j v.image.2 w
  exact clock_at D tags j v.image.2 w

/-- 同一实际图上只需处理受检剩余行。 -/
def LocalValues (K : F.Context G) {R : RawModel (E L)} {r : Obj V} {h d : N L}
    (W : DiagramFor K R (entries L r) h d) :=
  ∀ i n σ g, Pending K W i n σ g → AtRow K W (slot R h i) n σ

include a in
theorem Setup.direct_values (u : LocalValues K W) : Direct K W :=
  fun i n σ g v => a.row_at v.toSite (u i n σ g v)

def Values := ∀ {X : Type} [Nonempty X] {Y : Relation X} {M : Layer Y}
    [LinearOrder (N M)] [_root_.Zero (N M)] {s : RawModel (E M)}
    {H : R5UpperTruth.Frame M} {A : M.M} {J : H.Context A} {j z : N M} {a : Obj Y}
    {t : Bool} {k : N M} {Q : DiagramFor J s (entries M a) j k} {T S q : Obj Y},
    Setup J s P j z a t k Q T S q → LocalValues J Q

theorem finish_values (u : Values) : Finish := fun a => a.direct_values (u a)

theorem upper_values (u : Values) (p : PerSeed) :
    R5AdmissibleDomain.B p.globalWO < Bare.pto R5UpperEnumeration.UNamed :=
  upper_direct (finish_values u) p
end
end R5TranslateCombined.Eval
