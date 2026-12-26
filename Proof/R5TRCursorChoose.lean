import R5TRCursorTape
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
namespace R5TRCursor
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRHigher R5TRBooks
open R5TRAssembly R5TRHigher.Join
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {X : Type} {Γ : Ctx M X}
structure Choice (G : Ground M) where
  A : Axis M
  paid : Paid A
  all : ∀ x, A.has x

def choice (w : HasW G) : Choice G := by
  apply Classical.choice
  obtain ⟨E,I,h,k⟩ := w
  exact ⟨⟨⟨fun x => M.upper x I,G.edge E⟩,⟨⟨fun t => Simple.elem t (Term.const _),
    fun t u => G.edge_def (Term.const _) t u⟩,⟨k.1,k.2.1,k.2.2.1⟩,k.2.2.2⟩,h⟩⟩

namespace Choice
variable (b : Choice G) (D : M.R → M.R → Prop) (d : Binary (M:=M) D)

def Min (x t : M.R) := D x t ∧ ∀ v, D x v → ¬b.A.lt v t

include d in
theorem first (x : M.R) (e : ∃ t, D x t) : ∃! t, b.Min D x t := by
  obtain ⟨F,h⟩ := unary_family G.low (P:=D x) (fun t => d (Term.const _) t)
  obtain ⟨v,r⟩ := e
  obtain ⟨t,_,a,k⟩ := b.paid.wf F ⟨_,b.all v,(h _).mpr r⟩
  refine ⟨t,⟨(h _).mp a,fun u m l => k u (b.all _) l ((h _).mpr m)⟩,?_⟩
  intro y m
  exact ((b.paid.order.tri _ _ (b.all y) (b.all t)).resolve_left
    (fun l => k _ (b.all _) l ((h _).mpr m.1))).resolve_right (m.2 _ ((h _).mp a))

open scoped Classical in
def get (x : M.R) := if h : ∃ t, D x t then (b.first D d x h).choose else blank G

theorem getAt {x : M.R} (e : ∃ t, D x t) : D x (b.get D d x) := by
  unfold Choice.get; rw [dif_pos e]; exact (b.first D d x e).choose_spec.1.1

theorem getLow {x : X → M.R} (v : Real Γ x) : Real Γ (fun z => b.get D d (x z)) := by
  constructor
  intro _ Δ π r y t
  have a := v.comp r
  have m : Simple Δ (fun w => b.Min D (x (π w)) (y w) ∨ (¬∃ u, D (x (π w)) u) ∧ blank G = y w) := by
    refine ((a.binary (real t) d |>.and (allR ?_)).or
      ((Simple.neg (exR ?_)).and ((Real.const (blank G)).eq (real t))))
    · exact fun _ k _ p => ((a.comp k).binary (real p) d).imp (b.paid.low.lt p (k.real t)).neg
    · exact fun _ k _ p => (a.comp k).binary (real p) d
  refine m.congr ?_
  intro i
  unfold Choice.get
  split
  · next e =>
    have y := b.first D d _ e
    exact ⟨fun p => (y.unique y.choose_spec.1 (p.resolve_right (fun u => u.1 e))),
      fun q => .inl (q ▸ y.choose_spec.1)⟩
  next e => exact ⟨fun p => (p.resolve_left (fun u => e ⟨_,u.1⟩)).2,fun q => .inr ⟨e,q⟩⟩
end Choice
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {f : Frame path R} {facts : Facts M} {a : Start f facts}
variable {n : ℕ} {s : Stage G} (d : Setup a n s)
namespace Setup

include d in
theorem binary : Binary (M:=M) (fun x => Tape a n s x (endAt f (n+1) x)) :=
  fun x t => tapeLow d (real x) (endLow f _ (real x)) (real t)

def tape := (choice a.w).get (fun x => Tape a n s x (endAt f (n+1) x))
  (fun x t => tapeLow d (real x) (endLow f _ (real x)) (real t))

theorem loaded {J : Program a} {u : Program.State a s} {x : M.R} (v : J.Trace n s u)
    (y : G.edge (a.prev s) (last G) x) : Tape a n s x (endAt f (n+1) x) (d.tape x) :=
  (choice a.w).getAt _ d.binary (existsTape d v y)

def word (x : M.R) (j : M.N) := G.col (d.tape x) (G.succ j)

theorem wordLow {x : X → M.R} {j : X → M.N} (v : Real Γ x) (i : Local.Num Γ j) :
    Real Γ (fun z => d.word (x z) (j z)) :=
  G.col_def ((choice a.w).getLow _ d.binary v) (i.next G)
end Setup
end
end R5TRCursor
