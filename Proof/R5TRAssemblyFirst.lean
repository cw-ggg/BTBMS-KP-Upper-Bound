import R5TRNestReach
import R5TRNeighborsAlign
import R5TRPriceDrop
import R5TRHigher
import R5TRBooksChosen
import R5TRSplitReturn
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
namespace R5TRAssembly
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRHigher R5TRBooks
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {W : Window G} {F H L S : M.F} {P : Axis M} {facts : Facts M} {n : ℕ} {q tok : M.R}

structure Start (f : Frame path R) (facts : Facts M) where
  w : HasW G
  W : Window G
  F : M.F
  L : M.F
  P : Axis M
  H : M.F
  writes : Chart G (axis W) (Update f) F
  price : Price W F f P
  tails : Terminal W f L
  chart : Chart G (R5TRBooks.cells W) (Rule W F f (R5TRBooks.compare W f L) P) H

namespace Start
variable (a : Start f facts)

def D := frozen a.W f facts
def cmp := R5TRBooks.compare a.W f a.L
def bottomCmp := relation f a.cmp (event G G.zero false)
def B (α : M.R) := book a.W a.F f a.cmp a.H a.P a.w α
def U := mothers a.W a.H

def Offers (n : ℕ) (S : M.F) (q : M.R) := Presentation (a.D.rows f n S) q

theorem written : ∀ p, M.upper p a.U → Written G (axis a.W) a.F p := sub a.chart

theorem lift (inc : ∀ p, M.upper p S → M.upper p a.U) (r : a.Offers n S q) :
    Presentation (T f a.D (axisPaid a.W) a.F n) q :=
  ⟨fun i => liftOffer (fun x t => a.written x (inc x t)) (r.1 i),r.2⟩

def Old (E : Letters G) (b : M.R) := ∃ A : Axis M, A.Defined ∧ E.Preserves b A ∧
  (∀ x y z, A.has x → A.has y → A.has z → A.lt x y → A.lt y z → A.lt x z) ∧
  ∀ t, E.Used b t → A.has t ∧ (¬Bad G A ∨ ∃ v i, Chosen G a.P A v ∧ A.lt t (G.col v i) ∧ a.P.lt t (G.col v i))

def alphabet (q tok : M.R) := R5TRSplit.children f a.D a.W a.F q tok a.w

structure Pieces (q tok : M.R) : Prop where
  adjacent : R5TRSplit.Neighbors f a.D q
  existing : ∀ b, (a.alphabet q tok).classes.has b → ¬ R5TRSplit.Current G b → a.Old (a.alphabet q tok) b
  fresh : ∀ b, (a.alphabet q tok).classes.has b → R5TRSplit.Current G b →
    (a.alphabet q tok).Preserves b ((bottom a.W a.F f a.bottomCmp).row q)

theorem parts (inc : ∀ p, M.upper p S → M.upper p a.U)
    (pieces : ∀ q, a.Offers n S q → ∀ tok, G.edge (tokens a.W a.F) q tok → a.Pieces q tok) :
    Parts a.W a.F f facts n S a.bottomCmp := by
  refine ⟨fun p h => a.written p (inc p h),?_⟩
  intro q r tok t
  have p := pieces q r tok t
  refine ⟨⟨a.alphabet q tok,R5TRNeighbors.lists facts a.writes a.w (a.lift inc r) t p.adjacent,?_⟩⟩
  intro b hb
  by_cases cur : R5TRSplit.Current G b
  · exact .inr ⟨p.fresh _ hb cur,fun _ u => (R5TRSplit.signed facts a.w t a.bottomCmp cur u).2⟩
  obtain ⟨A,l,c,tr,old⟩ := p.existing _ hb cur
  refine .inl ⟨A,l,c,?_⟩
  intro x u
  obtain ⟨e,g|⟨v,i,mv,d,k⟩⟩ := old _ u
  · exact ⟨e,fun ⟨w,h,_⟩ => g ⟨w,h⟩⟩
  exact cheaper mv e d k tr

def Exit (q tok : M.R) := R5TRBooks.One a.W a.F f a.L a.H a.P (G.pair q tok)

def FamilyAt (q : M.R) := ∀ i, M.upper (Rows.mother G (G.col q i)) a.U

theorem family (inc : ∀ p, M.upper p S → M.upper p a.U) (r : a.Offers n S q) : a.FamilyAt q := by
  intro i
  obtain ⟨p,j,x,h,e⟩ := r.1 i
  rw [e,(Rows.fields _ _ _).2]; exact inc _ h.1

theorem back (g : a.FamilyAt q) {s : M.R} (hs : (old G).has s) : Family a.W a.H s q := by
  intro i
  obtain ⟨j,l⟩ := (mothersAt a.W a.H _).mp (g i)
  refine ⟨_,(R5TRBooks.sides G _ (G.numeral j)).1,?_⟩
  rcases R5TRPropagate.view G hs with rfl|⟨n,b,rfl⟩
  · exact (selectedAt a.W a.H _ _).mp l
  exact (selectedBefore a.chart (endHere G) l).2 _ hs (prior G n b)

theorem nest : Nest a.W a.H f := R5TRNest.nest facts a.writes a.chart

theorem first
    (u : ∀ q, a.Offers 0 a.U q → ∀ tok, G.edge (tokens a.W a.F) q tok → a.Pieces q tok ∧ a.Exit q tok) :
    Base a.W a.F f facts a.U a.bottomCmp (live a.W a.F f a.H a.w) (relation f a.cmp (last G)) := by
  refine ⟨a.parts (fun _ h => h) (fun q r t h => (u q r t h).1),?_⟩
  exact fun q r t h => selectedCuts facts a.w a.writes a.chart a.price a.tails a.nest r h (u q r t h).2
end Start

/- Adapted from R5TRBooks.sheet. The actual joint family replaces the grade-zero test. -/
variable (facts : Facts M) {s : M.R}
local notation "C" => R5TRBooks.compare W f L
local notation "α" => G.pair q tok
local notation "a₀" => stamp G α
include facts in
theorem sharedSheet (w : HasW G) (c : Chart G (axis W) (Update f) F)
    (h : Chart G (R5TRBooks.cells W) (Rule W F f C P) H) (p : Price W F f P) (tails : Terminal W f L)
    (e : Nest W H f) (t : G.edge (tokens W F) q tok)
    (n : ∀ z, (old G).has z → Family W H z q) (hs : (old G).has s) (k : Option M.N)
    (cursor : ∀ x, pos f s x = (book W F f C H P w α).pos R k x) :
    (book W F f C H P w α).Sheet R s k := by
  have g := beforeAt W F f w C H P α s
  have v := onSheet W F f w C H P α s
  constructor
  · exact fun _ u => p.support _ u.1
  · intro x b u
    rw [v,tagAt,←cursor]
    exact and_iff_right ((g _).mp u)
  · intro x u
    have z := (g _).mp u
    obtain ⟨b,hb,y⟩ := total facts c h e hs z
    exact ⟨_,hb,(v _ _).mpr ⟨z,y⟩⟩
  · intro x b
    rw [v,g]
    change ((allRows W F f C H w s).row b).has x ↔ _
    rw [allAt]
    exact ⟨fun j => ⟨j.1,j⟩,And.right⟩
  · intro x y b
    rw [←cursor,←cursor]
    exact relationAt f C s b x y
  · intro b x y z
    change let U := (allRows W F f C H w s).row b
           U.has x → U.has y → U.has z → U.lt x y → U.lt y z → U.lt x z
    rw [allAt]
    intro _ _ _ _ l m
    exact (compareAt W f L x (pos f s x) z (pos f s z)).mpr (lexTrans facts tails
      ((compareAt W f L x (pos f s x) y (pos f s y)).mp l)
      ((compareAt W f L y (pos f s y) z (pos f s z)).mp m))
  · exact (fibreAt W F f w C H s a₀).trans (allAt W F f w C H s a₀).symm
  · exact fun _ u => (g _).mpr (selectedBefore h hs u)
  intro u y i
  change Chosen G P ((fibre W F f C H w a₀).row s) u at y
  rw [fibreAt] at y
  have named : (names W).has a₀ := .inr (stamped W _)
  exact (selectedAt W H _ _).mpr ⟨_,named,(R5TRBooks.read h hs named _).mpr
    ⟨.inl (keepNow w c h t hs (n _ hs)),u,y,i,rfl⟩⟩


namespace Start
variable {facts} (a : Start f facts)

theorem fields (g : a.FamilyAt q)
    (t : G.edge (tokens a.W a.F) q tok) (one : a.Exit q tok) :
    Fields a.W a.F f facts (a.B (G.pair q tok)) (G.pair q tok) := by
  have sheets {s} := sharedSheet (s:=s) (facts:=facts) a.w a.writes a.chart a.price a.tails a.nest t (fun _ h => a.back g h)
  have fin (k b) := sheets (here G k b) (some k) (finitePos f k b)
  refine ⟨⟨letters a.W a.F f facts a.w a.L a.H a.P (G.pair q tok) a.writes a.price.paid a.tails,fin,
    sheets (endHere G) none (lastPos f),fun k _ _ u v l =>
    sender facts a.w a.writes a.chart a.price a.tails a.nest one fin k u v l⟩,rfl,
    fun x u => ((domainAt a.W a.F f x).mp u).2,?_,?_⟩
  · exact fun x u v => (domainAt a.W a.F f x).mpr ⟨u,_,stamped a.W _,v⟩
  exact fun x k _ => (lookupAt f x k _).trans (queried a.W f facts _ _ _).symm
end Start
end
end R5TRAssembly
