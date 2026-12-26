import R5TRClosedListWord
import R5TRClosedListRaw
import R5TRClosedWidth
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosedList
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRAlignment.Frame R5TRRegistration R5TRClock
open R5TRSplit (startAt total part)
open R5TRLastWord (trunk)
open R5UpperKernel (weakIndex weak_test)
open R4Validity (enc)
open TBMS.Native (Expr ExprLt)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {X : Type} {Γ : Ctx M X}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {m : ℕ} {path : R5TRClock.Path m G}
  (f : Frame path R)
open R5TRClosed (shape key pr_norm pool compareAt record firstPool)
open R5TRSplit (count owner leftEnd rightEnd piece readCol parentAt)
open R5TRTerminal (Body Children selected)
open R5TRAssembly (Start)
open R5TRClosed (onSigns shortChosen)
variable {f} {facts : Facts M} {q : M.R} {B : Axis M} {D : M.N → M.N → M.N → M.R}

/-- On the physical stream the graph really reads the selected record. -/
def body (facts : Facts M) (C : Children G B) (K : Keys f q C.letters D) :
    Body G (selected G (pool f) q) B where
  children := C
  blocks := {
    graph := rows f D K.low
    total := by
      rintro _ ⟨⟨s,a,_,rfl,c⟩,m⟩
      obtain ⟨u,r,_⟩ := total f D K.low s a
      exact ⟨u,padded K C.defined C.linear ⟨⟨_,c⟩,m⟩ ((rowAt f D K.low s a u).mp r),r⟩
    strict := by
      rintro _ _ u v ⟨⟨s,a,_,rfl,c⟩,m⟩ ⟨⟨t,b,_,rfl,z⟩,n⟩ p _ _ r w
      exact strict K facts ⟨⟨_,c⟩,m⟩ ⟨⟨_,z⟩,n⟩ p ((rowAt f D K.low s a u).mp r)
        ((rowAt f D K.low t b v).mp w) }

variable (A : Start f facts) (C : Children G (firstPool A))

/-- The final choice in Span.End is the original signs order. -/
def inner (K : Keys f (shortChosen A).choose C.letters (letters f)) :
    ∀ q, Chosen G A.W.signs (pool f) q → Body G (selected G (pool f) q) (firstPool A) :=
  fun _ h => onSigns A (body facts C K) h

/-- A concrete instance of the terminal interface, including the original tie. -/
def start (K : Keys f (shortChosen A).choose C.letters (letters f)) :
    R5TRTerminal.Start f (firstPool A) :=
  ⟨pool f,R5TRTerminal.closedLow f _,A.W.signs,A.W.well,fun _ _ => rfl,
    R5TRClosed.outer f facts,inner A C K⟩

theorem badFirst (K : Keys f (shortChosen A).choose C.letters (letters f)) : Bad G (firstPool A) := by
  apply R5TRTerminal.startBad f A.w _ (start A C K)
  unfold firstPool
  rw [←R5TRAssembly.Page.rowAt (R5TRAssembly.Page.nakedSound A)]
  exact R5TRTerminal.Initial.defined _ _ _

end
end R5TRClosedList
