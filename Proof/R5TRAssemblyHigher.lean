import R5TRAssemblyJoin
import R5TRPriceOrder
import R5TRLastWordOrder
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
open R5TRHigher.Join
namespace Start
variable (f : Frame path R) (facts : Facts M)

def actual (w : HasW G) (sch : RealClock.Scheme G) : Start f facts := by
  let W := Classical.choice (window G w)
  let F := (R5TRRegistration.build f sch (axisPaid W)).choose
  have price := R5TRPrice.certified f W F w
  have h := R5TRBooks.build W F f w (R5TRLastWord.C f W facts) _ sch price.paid
  exact ⟨w,W,F,_,_,h.choose,(R5TRRegistration.build f sch (axisPaid W)).choose_spec,
    price,R5TRLastWord.terminal facts,h.choose_spec⟩

variable {f facts}
theorem cheaperAt (w : HasW G) (sch : RealClock.Scheme G) {s b c : M.N} {x y d e : M.R}
    (u : G.col x G.zero = mother G s c d) (v : G.col y G.zero = mother G s b e)
    (l : Step f s b c) : (actual f facts w sch).P.lt x y := by
  left
  rw [R5TRPrice.costAt f u,R5TRPrice.costAt f v]
  exact R5TRPrice.step facts l
end Start

namespace Page
variable (p : Page G) (a : Start f facts)

def full (s : M.R) : Pools G :=
  ⟨graph G (E:=fun b => (p.row a s b).has) (fun b x => (p.xLow (Real.const _) (real x)).and
    (tagLow f (real x) (p.cursor.low (Real.const _) (real x)) (real b))),
   graph G (E:=fun _ z => p.cmp a s (G.col z G.zero) (G.col z G.one))
    (fun _ z => p.cmpLow a (Real.const _) (G.col_def (real z) (Local.Num.const _))
      (G.col_def (real z) (Local.Num.const _)))⟩

def fibre (b : M.R) : Pools G :=
  ⟨graph G (E:=fun s => (p.row a s b).has) (fun s x => (p.xLow (real s) (real x)).and
    (tagLow f (real x) (p.cursor.low (real s) (real x)) (Real.const _))),
   graph G (E:=fun s z => p.cmp a s (G.col z G.zero) (G.col z G.one))
    (fun s z => p.cmpLow a (real s) (G.col_def (real z) (Local.Num.const _))
      (G.col_def (real z) (Local.Num.const _)))⟩

theorem fullAt (s b : M.R) : (p.full a s).row b = p.row a s b := by
  apply axisEq
  · intro x
    exact graphAt G (E:=fun b => (p.row a s b).has) (fun b x => (p.xLow (Real.const _) (real x)).and
    (tagLow f (real x) (p.cursor.low (Real.const _) (real x)) (real b))) b x
  intro x y
  refine (graphAt G (E:=fun _ z => p.cmp a s (G.col z G.zero) (G.col z G.one))
    (fun _ z => p.cmpLow a (Real.const _) (G.col_def (real z) (Local.Num.const _))
      (G.col_def (real z) (Local.Num.const _))) b (G.pair x y)).trans ?_
  rw [(R5TRBooks.sides G x y).1,(R5TRBooks.sides G x y).2]; rfl

theorem fibreAt (s b : M.R) : (p.fibre a b).row s = p.row a s b := by
  apply axisEq
  · intro x
    exact graphAt G (E:=fun s => (p.row a s b).has) (fun s x => (p.xLow (real s) (real x)).and
    (tagLow f (real x) (p.cursor.low (real s) (real x)) (Real.const _))) s x
  intro x y
  refine (graphAt G (E:=fun s z => p.cmp a s (G.col z G.zero) (G.col z G.one))
    (fun s z => p.cmpLow a (real s) (G.col_def (real z) (Local.Num.const _))
      (G.col_def (real z) (Local.Num.const _))) s (G.pair x y)).trans ?_
  rw [(R5TRBooks.sides G x y).1,(R5TRBooks.sides G x y).2]; rfl

theorem trans (s x y z : M.R) (l : p.cmp a s x y) (k : p.cmp a s y z) : p.cmp a s x z :=
  (compareAt a.W f a.L x _ z _).mpr (lexTrans facts a.tails
    ((compareAt a.W f a.L x _ y _).mp l) ((compareAt a.W f a.L y _ z _).mp k))
end Page

structure Span (a : Start f facts) where
  p : Page G
  init : M.R
  top : M.R
  sound : p.Sound a
  entry : p.entry = BeforeCut a.W a.F f a.H (last G)
  here : p.axis.has init
  first : ∀ s, p.axis.has s → init = s ∨ p.axis.lt init s
  lastAt : p.Last top
  cursor : ∀ x, p.cursor.atCut init x = limit R (col f x)
  marks : ∀ x, G.edge p.marks init x ↔ G.edge (selected a.W a.H) (last G) x

structure Codes (G : Ground M) where
  word : M.R → M.N → M.R
  boundary : M.R → M.R
  right : M.R → M.R
  colour : M.R → M.N → M.R

namespace Span
variable {a : Start f facts} (r : Span a) (c : Codes G) (α : M.R)

def start (a : Start f facts) : Span a :=
  ⟨Page.start a,_,_,Page.startSound a,rfl,rfl,fun _ h => .inl (Eq.symm h),
    ⟨rfl,fun _ h => .inl h⟩,lastPos f,Page.startAt a _⟩

def Projects (S : M.F) := ∀ p, M.upper p S ↔ ∃ j, G.edge r.p.marks r.top (G.pair p (G.numeral j))

theorem initMark {s x : M.R} (hs : r.p.axis.has s) (y : G.edge r.p.marks s x) :
    G.edge (selected a.W a.H) (last G) x := by
  apply (r.marks _).mp
  rcases r.first s hs with e|l
  · rwa [e]
  exact (r.sound.prev _ hs _ y).1.2 _ r.here l

theorem sub (proj : r.Projects S) (p : M.R) (hp : M.upper p S) : M.upper p a.U := by
  obtain ⟨j,h⟩ := (proj p).mp hp
  exact (mothersAt a.W a.H p).mpr ⟨j,r.initMark r.lastAt.mem h⟩

def Slot (a : Start f facts) (x : M.R) (j : M.N) (y : M.R) := ∃ s b d k H,
  x = name G s b (limit R (col f x)) d ∧ f.At s b j k H ∧
  a.D.Whole R (mother G s b d) b H y

open scoped Classical in
def key (a : Start f facts) (x : M.R) (j : M.N) :=
  if h : ∃ y, Slot a x j y then h.choose else G.numeral G.zero

theorem keyAt {x d : M.R} {s b j k H : M.N}
    (e : x = name G s b (limit R (col f x)) d) (h : f.At s b j k H) :
    a.D.Whole R (mother G s b d) b H (key a x j) := by
  obtain ⟨y,t,_⟩ := a.D.existsWhole R (mother G s b d) b H
  have z : ∃ y, Slot a x j y := ⟨y,s,b,d,k,H,e,h,t⟩
  rw [key,dif_pos z]
  obtain ⟨_,_,_,_,_,u,v,w⟩ := z.choose_spec
  obtain ⟨rfl,rfl,_,rfl⟩ := nameInj (e.symm.trans u)
  have same := congrArg R.right (R.succ_injective (Eq.trans (Eq.symm v) h))
  rw [R.right_pair,R.right_pair] at same
  rwa [same] at w

def run : Run G where
  axis := r.p.axis
  init := r.init
  top := r.top
  selected := r.p.marks
  labels s := flip G (r.p.full a s).carrier
  full := r.p.full a
  fibres := r.p.fibre a (stamp G α)
  cut := r.p.cursor.atCut
  word := c.word
  boundary := c.boundary
  right := c.right
  colour := c.colour
  key := key a
local notation "B" => a.B α
local notation "C" => r.run c α

theorem dom (s x : M.R) : (C).X B s x ↔ r.p.XAt s x := by
  unfold Run.X Page.XAt
  rw [r.entry]
  exact and_congr (beforeAt a.W a.F f a.w a.cmp a.H a.P α _ x) Iff.rfl

theorem label (s x b : M.R) : G.edge ((C).labels s) x b ↔ (r.p.row a s b).has x := by
  refine (flipAt G _ x b).trans ?_
  change ((r.p.full a s).row b).has x ↔ _
  rw [Page.fullAt]

theorem roster (proj : r.Projects S) : Roster a.W f B C S := by
  refine ⟨r.lastAt.mem,r.here,r.lastAt.max,proj,fun x h => (r.dom c α _ x).mpr
    (r.sound.prev _ r.lastAt.mem _ h).1,fun _ h => (r.marks _).mp h,?_,?_,?_⟩
  · exact fun x k b _ _ _ _ v => (lookupAt f x k b).mp v
  · exact fun _ h l => .inr ⟨h,stamped a.W _,l⟩
  intro s x hs h
  obtain ⟨v,b,t⟩ := r.sound.prev _ hs _ h
  exact ⟨b,(r.label c α _ _ _).mpr ⟨v,t⟩,(tagAt a.W a.F f a.w a.cmp a.H a.P α _ _ _).mpr t⟩

theorem total {s x : M.R} (v : r.p.XAt s x)
    (l : limit R (col f x) ≤ r.p.cursor.atCut s x) :
    ∃ b, (names a.W).has b ∧ Tag f x (r.p.cursor.atCut s x) b := by
  have d := r.sound.source _ v.1
  rcases l.eq_or_lt with eq|lt
  · have z := v.1
    rw [r.entry] at z
    rw [←eq,←lastPos f]
    exact R5TRBooks.total facts a.writes a.chart a.nest (endHere G) z
  rcases R5TRTrack.view R (r.p.cursor.atCut s x) with e|⟨j,e⟩
  · rw [e,R.z] at lt; exact (not_lt.mpr (R.M.zero _) lt).elim
  rw [e]
  rcases R5TRTrack.view R (R5TRPropagate.entry R (col f x) (R.S j)) with u|⟨k,u⟩
  · exact ⟨_,.inl rfl,.inl ⟨u,rfl⟩⟩
  have v' := u.trans (congrArg R.S (R.pair_unpair k).symm)
  obtain ⟨b,t⟩ := R5TRNest.later facts a.writes d v'
  exact ⟨_,.inr (refMem a.writes ((domainAt a.W a.F f x).mp d).2 t),.inr ⟨_,_,v',t⟩⟩

end Span
end
end R5TRAssembly
