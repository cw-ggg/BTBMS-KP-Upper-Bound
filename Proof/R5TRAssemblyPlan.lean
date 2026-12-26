import R5TRAssemblyData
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

def base (G : Ground M) : Stage G := ⟨point G,[]⟩

structure Program (a : Start f facts) where
  cursor : ℕ → Stage G → Cursor G

namespace Start
variable (a : Start f facts)

def prev (s : Stage G) := match s.tables with
  | [] => selected a.W a.H
  | K::_ => Slice.marks a K

def mothersOf (s : Stage G) := (unary_family G.low (P:=fun p => ∃ j,
    G.edge (a.prev s) (last G) (G.pair p (G.numeral j)))
  (fun p => exN fun _ r _ j => (Real.const (last G)).edge G
    ((real (r.real p)).pair G ((num j).numeral G)) (Term.const _))).choose

theorem mem (s : Stage G) (p : M.R) : M.upper p (a.mothersOf s) ↔
    ∃ j, G.edge (a.prev s) (last G) (G.pair p (G.numeral j)) :=
  (unary_family G.low (P:=fun p => ∃ j, G.edge (a.prev s) (last G) (G.pair p (G.numeral j)))
    (fun p => exN fun _ r _ j => (Real.const (last G)).edge G
      ((real (r.real p)).pair G ((num j).numeral G)) (Term.const _))).choose_spec _

def rows (i : ℕ) (s : Stage G) := a.D.rows f i (a.mothersOf s)
def segment (i : ℕ) (s : Stage G) := cuts G s.colors (a.rows i s).colors
end Start
namespace Program
variable {a : Start f facts} (J : Program a) (i : ℕ) (s : Stage G)

/-- This predicate is defined before proving anything about the new colours. -/
def rule (K : M.F) (z x : M.R) :=
  let p (t b : M.R) : Axis M :=
    ⟨fun y => (G.edge (a.prev s) (last G) y ∧ ∀ u, (a.segment i s).has u →
      (a.segment i s).lt u t → Slice.mark a K u y) ∧ Tag f y ((J.cursor i s).atCut t y) b,
     fun y v => G.edge a.cmp (Table.key (G:=G) y ((J.cursor i s).atCut t y))
       (Table.key (G:=G) v ((J.cursor i s).atCut t v))⟩
  ∃ t b, z = idx G t b ∧
    ((∀ c, (names a.W).has c → (names a.W).lt c b → ¬Bad G (p t c)) ∨
     ∃ q tok, b = stamp G (G.pair q tok) ∧ G.edge (tokens a.W a.F) q tok ∧
       ∀ j, ∃ c y, (names a.W).has c ∧ (names a.W).lt c b ∧
         G.col y G.zero = Register.mom G q j ∧ G.edge K (idx G t c) y) ∧
    ∃ u, Chosen G a.P (p t b) u ∧ ∃ j, G.col u j = x

def plan : Plan G := ⟨names a.W,a.rows,J.rule⟩

def slice (paid : Paid (a.segment i s)) : Slice G := ⟨_,paid,a.prev s,last G,J.cursor i s⟩

theorem same (paid : Paid (a.segment i s)) : (J.slice i s paid).rule a = J.plan.rule i s := rfl

structure State (a : Start f facts) (s : Stage G) where
  r : Span a
  paid : Paid s.colors
  out : ∀ x, G.edge (a.prev s) (last G) x ↔ G.edge r.p.marks r.top x

namespace State
variable {s} (u : State a s)

theorem projects : u.r.Projects (a.mothersOf s) := fun p =>
  (a.mem s p).trans (exists_congr fun _ => u.out _)

def zero (a : Start f facts) : State a (base G) :=
  ⟨Span.start a,pointPaid G,fun _ => (Page.startAt a _ _).symm⟩

def push (K : M.F) (pay : Paid (a.rows i s).colors) (h : Chart G (J.plan.clock i s) (J.plan.rule i s) K) :
    State a (s.next (a.rows i s) K) := by
  let d := J.slice i s (cutsPaid G _ _ a.w u.paid pay)
  let p := d.page a K
  let r := u.r
  have e : p.entry = G.edge r.p.marks r.top := funext fun x => propext (u.out x)
  have g : p.Sound a := Slice.sound (a:=a) (d:=d) h
    (fun _ v => r.sound.source _ (r.sound.prev _ r.lastAt.mem _ ((u.out _).mp v)).1.1)
  have l := Page.lastCuts (d:=p) (A:=s.colors) (B:=(a.rows i s).colors) rfl r.p
  refine ⟨⟨r.p.join p,left G r.init,_,Page.joined r.sound g r.lastAt e,r.entry,lhs _ r.here,
    ?_,l,fun x => (r.p.cutL p r.init x).trans (r.cursor x),
    fun x => (r.p.markL p r.init x).trans (r.marks x)⟩,
    sumPaid G _ _ u.paid pay,fun x => (r.p.markR p (last G) x).symm⟩
  rintro _ (⟨_,v,rfl⟩|⟨_,v,rfl⟩)
  · exact (r.first _ v).imp (congrArg (left G)) (Join.low _ r.here)
  exact .inr (cross r.here v)
end State

inductive Trace : ∀ _ : ℕ, ∀ s : Stage G, State a s → Prop where
  | origin : Trace 0 (base G) (State.zero a)
  | push {i s u} (v : Trace i s u) (K : M.F) (pay : Paid (a.rows i s).colors)
      (h : Chart G (J.plan.clock i s) (J.plan.rule i s) K) :
      Trace (i+1) _ (u.push J i K pay h)

variable {s i J} {u : State a s}
theorem history (v : J.Trace i s u) : History J.plan (base G) i s u.r.p.axis := by
  induction v with
  | origin => exact ⟨rfl,rfl⟩
  | push _ _ _ h ih => exact ⟨_,_,_,ih,h,rfl,rfl⟩

structure Checks (J : Program a) : Prop where
  first : ∀ q, a.Offers 0 a.U q → ∀ tok, G.edge (tokens a.W a.F) q tok → a.Pieces q tok ∧ a.Exit q tok
  later : ∀ j, j+1 < m-1 → ∀ t (v : State a t), J.Trace (j+1) t v →
    v.r.Check t.colors (j+1) (a.mothersOf t)

theorem prepared (h : J.Checks) (v : J.Trace i s u) (hi : i < m-1) :
    Prepared a.W a.F f facts i (a.mothersOf s) s.colors u.r.p.axis := by
  cases i with
  | zero =>
    cases v
    exact ⟨_,_,_,a.first h.first⟩
  | succ j => exact ⟨_,_,u.r.data u.projects (h.later j hi s u v)⟩

theorem reached (h : J.Checks) (v : J.plan.Done (base G) i s) (hi : i ≤ m-1) :
    ∃ u, J.Trace i s u := by
  induction i generalizing s with
  | zero => change s = base G at v; subst s; exact ⟨_,.origin⟩
  | succ j ih =>
    obtain ⟨t,K,d,z,rfl⟩ := v
    obtain ⟨b,y⟩ := ih d (Nat.le_of_succ_le hi)
    exact ⟨_,.push y K ((prepared h y hi).paid a.w a.writes) z⟩

theorem step (h : J.Checks) (i : ℕ) (hi : i < m-1) (s : Stage G)
    (v : J.plan.Done (base G) i s) (_ : Paid s.colors) :
    (J.plan.rows i s).FiniteRows ∧ Nonempty (f.Physical i (J.plan.rows i s)) ∧ Lower (M:=M) (J.plan.rule i s) := by
  obtain ⟨b,y⟩ := reached h v hi.le
  have g := prepared h y hi
  have d := cutsPaid G _ _ a.w b.paid (g.paid a.w a.writes)
  exact ⟨a.D.finite f i _ facts,g.physical a.w a.writes,(J.slice i s d).lower a⟩

theorem through (h : J.Checks) (sch : RealClock.Scheme G) (hi : i ≤ m-1) :
    ∃ s, J.plan.Done (base G) i s ∧ ∃ u, J.Trace i s u := by
  obtain ⟨s,v,_⟩ := J.plan.through sch a.w i (base G) (namesPaid a.W) (pointPaid G) (by
    intro j l t d p
    obtain ⟨r,⟨w⟩,y⟩ := step h j (l.trans_le hi) t d p
    exact ⟨r,⟨(f.layer facts w).receipt (falls path facts)⟩,y⟩)
  exact ⟨_,v,reached h v hi⟩
end Program
end
end R5TRAssembly
