import R5TranslateLowCall
import R5TranslateRecMatrix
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
open GapStudy.RealClock.Syntax (clock cut edge)
open R5UpperChecker (emit put)
variable (R)

def raw (p : OneY.PairPTO.ACA.Second.Formula) := T.eval R (T.fixed p) R.zero

theorem raw_eq (p : OneY.PairPTO.ACA.Second.Formula) (x : N L) :
    T.eval R (T.fixed p) x = raw R p := by
  unfold raw
  induction p <;> simp only [T.fixed,T.eqn,T.mem,T.rel,T.nt,T.conj,T.someN,T.someS,T.eval, *]

def pre := Con R (raw R (put GapStudy.GapNext.Weak.Syntax.tagGuard)) (raw R (emit clock))
def gate := raw R (put (.elem 0 1))
def past := raw R (put cut)
def pair := raw R (put (edge 1 1 0))
def bit (b : N L) := both R (pair R) b
def hist (b : N L) := Con R (past R) (allF R 1 (bit R b))
def stage (b : N L) := imp R (gate R) (someF R (hist R b))
def rows (b : N L) := allF R 1 (stage R b)
def ax (b : N L) := imp R (pre R) (someF R (rows R b))

theorem ax_eq (b : N L) : T.eval R shell b = ax R b := by
  simp only [shell,topEx,T.arr,T.both,T.conj,T.someS,T.nt,T.eval,raw_eq]
  rfl

def Fname (b : N L) := fresh R (neg R (rows R b))
def iname (b : N L) := fresh R (stage R b)
def Hname (b : N L) := fresh R (neg R (hist R b))
def xname (b : N L) := fresh R (bit R b)

def e₀ (b : N L) := init R (dep R (ax R b))
def e₁ (b : N L) := bind R 2 (e₀ R b) (Fname R b)
def e₂ (b : N L) := bind R 1 (e₁ R b) (iname R b)
def e₃ (b : N L) := bind R 2 (e₂ R b) (Hname R b)
def e₄ (b : N L) := bind R 1 (e₃ R b) (xname R b)

def topAt (x p : N L) := neg R (allAt R 2 x (neg R p))

def solveCode (b : N L) := topAt R (Fname R b) (allAt R 1 (iname R b)
  (imp R (code R (e₂ R b) (gate R)) (topAt R (Hname R b)
    (Con R (code R (e₃ R b) (past R)) (allAt R 1 (xname R b)
      (both R (code R (e₄ R b) (pair R)) (code R (e₄ R b) b)))))))

variable {R}
structure Spine (R : RawModel (E L)) (b : N L) : Prop where
  cover : R5TranslateLow.cover R (dep R (ax R b)) (ax R b)
  premise : Call R (e₀ R b) (pre R)
  row : Call R (e₂ R b) (gate R)
  history : Call R (e₃ R b) (past R)
  digit : Call R (e₄ R b) (pair R)
  matrix : Call R (e₄ R b) b
  equation : code R (e₀ R b) (ax R b) = imp R (code R (e₀ R b) (pre R)) (solveCode R b)

theorem spine (b : N L) (c : cover R (dep R (ax R b)) (ax R b))
    (h : Checked R (e₀ R b) (ax R b)) : Spine R b := by
  obtain ⟨t₀,s₀,h₀⟩ := h.root.arr
  obtain ⟨s₁,h₁⟩ := s₀.someF
  obtain ⟨s₂,h₂⟩ := s₁.allF (j:=1) (.inl rfl)
  obtain ⟨t₂,b₂,k₂⟩ := s₂.arr
  obtain ⟨s₃,h₃⟩ := b₂.someF
  obtain ⟨t₃,b₃,k₃⟩ := s₃.and
  obtain ⟨s₄,h₄⟩ := b₃.allF (j:=1) (.inl rfl)
  obtain ⟨t₄,b₄,k₄⟩ := s₄.both
  refine ⟨c,t₀,t₂,t₃,t₄,b₄,?_⟩
  exact h₀.trans (congrArg (imp R _) (h₁.trans (congrArg (topAt R _) (h₂.trans
    (congrArg (allAt R 1 _) (k₂.trans (congrArg (imp R _) (h₃.trans (congrArg (topAt R _)
    (k₃.trans (congrArg (Con R _) (h₄.trans (congrArg (allAt R 1 _) k₄)))))))))))))
end
end R5TranslateLow
