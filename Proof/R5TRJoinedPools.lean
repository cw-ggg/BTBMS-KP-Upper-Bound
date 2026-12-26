import R5TRJoinedEnd
import R5TRClosedWidth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace R5TRJoined
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRAssembly
open R5TRNeighbors
open R5TRSplit (Current)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {P B : Axis M} {q tok b : M.R} {n : ℕ} {S : M.F}
open R5TRPrice (cost costLow)
open OmegaY.PTO.Gap.SetTree (Term)

/-- Forget the log and the static slot only for the closed-root comparison. -/
def root (G : Ground M) (x : M.R) :=
  G.pair (G.col (G.col x G.zero) G.zero) (G.numeral G.zero)

def closed (f : Frame path R) : Axis M :=
  ⟨fun x => (R5TRClosed.pool f).has (root G x) ∧ ∃ s b d, G.col x G.zero = mother G s b d,
   fun x y => (R5TRClosed.pool f).lt (root G x) (root G y)⟩

theorem defined (f : Frame path R) : (closed f).Defined := by
  have low {X : Type} {Γ : Ctx M X} {x : X → M.R} (r : Real Γ x) : Real Γ (fun w => root G (x w)) :=
    (G.col_def (G.col_def r (Local.Num.const _)) (Local.Num.const _)).pair G (Real.const _)
  have d := R5TRTerminal.closedLow f (R5TRClosed.closedCmp f)
  refine ⟨?_,fun x y => (low (real x)).binary (low (real y)) d.lt⟩
  intro _ _ _ x
  refine ((low (real x)).unary d.has).and (exN ?_)
  intro _ _ _ i _ s
  refine exN ?_
  intro _ _ _ j _ b
  exact exR fun _ k _ v => (G.col_def (real ((i.trans (j.trans k)).real x)) (Local.Num.const _)).eq
    (motherLow G (num ((j.trans k).num s)) (num (k.num b)) (real v))

theorem member {x y : M.R} (pair : ClosedPair f x y) : (closed f).has x := by
  obtain ⟨s,i,j,E,A,D,U,eq,log,tip,_⟩ := pair
  refine ⟨?_,s,j,_,eq⟩
  rw [root,eq,mother,(R5TRBooks.sides G _ _).1,←tip]
  exact R5TRClosed.closedAt.mpr log.1

variable (f) (W : Window G)
/-- Adapt the internal minimum argument of `R5TRClosed.shortPaid` to the
original mass on closed aliases. -/
def rate : Axis M where
  has := (closed f).has
  lt x y := cost f x < cost f y ∨ cost f x = cost f y ∧ W.signs.lt x y

theorem ratePaid : Paid (rate f W) := by
  have p := W.well
  have all (x) : W.signs.has x := rfl
  have low : Unary (M:=M) (closed f).has := (defined f).has
  constructor
  · constructor
    · exact low
    intro _ _ _ _ a b
    simp only [rate,←R.less]
    have u := costLow f (real a)
    have v := costLow f (real b)
    exact (u.lt v).or ((u.eq v).and (p.low.lt a b))
  · constructor
    · intro x _ l
      exact l.elim (lt_irrefl _) (fun h => p.order.irrefl _ (all x) h.2)
    · intro x y z _ _ _ a b
      rcases a with a|⟨a,r⟩ <;> rcases b with b|⟨b,t⟩
      · exact .inl (a.trans b)
      · exact .inl (a.trans_eq b)
      · exact .inl (a.trans_lt b)
      exact .inr ⟨a.trans b,p.order.trans _ _ _ (all x) (all y) (all z) r t⟩
    intro x y _ _
    rcases lt_trichotomy (cost f x) (cost f y) with l|e|l
    · exact .inl (.inl l)
    · rcases p.order.tri _ _ (all x) (all y) with b|h|b
      · exact .inl (.inr ⟨e,b⟩)
      · exact .inr (.inl h)
      exact .inr (.inr (.inr ⟨e.symm,b⟩))
    exact .inr (.inr (.inl l))
  rintro D ⟨x,h,d⟩
  let ok (y : M.R) := (closed f).has y ∧ M.upper y D
  have low : Unary (M:=M) ok := fun y => (low y).and (Simple.elem y (Term.const _))
  have g : Simple (numCtx M) (fun i => ∃ y, ok y ∧ cost f y = i) := by
    refine exR ?_
    exact fun _ r _ y => (low y).and ((costLow f (real y)).eq (num (r.num (numId M))))
  obtain ⟨n,⟨u,k,e⟩,min⟩ := leastNumber G g ⟨_,x,⟨h,d⟩,rfl⟩
  obtain ⟨Y,t⟩ := unary_family G.low (P:=fun y => ok y ∧ cost f y = n)
    (fun y => (low y).and ((costLow f (real y)).eq (Local.Num.const _)))
  obtain ⟨y,_,v,r⟩ := p.wf Y ⟨u,all _,(t _).mpr ⟨k,e⟩⟩
  obtain ⟨⟨b,c⟩,eq⟩ := (t _).mp v
  refine ⟨y,b,c,?_⟩
  rintro z hz (l|⟨l,a⟩) dz
  · exact min (cost f z) (by rw [R.less]; exact l.trans_eq eq) ⟨z,⟨hz,dz⟩,rfl⟩
  exact r _ (all z) a ((t _).mpr ⟨⟨hz,dz⟩,l.trans eq⟩)

variable {f}
theorem pool (facts : Facts M) : ClosedPool f (rate f W) (closed f) :=
  ⟨defined f,fun x y z i j k => R5TRClosed.transitive (facts:=facts) (f:=f)
    (root G x) (root G y) (root G z) i.1 j.1 k.1,
    ratePaid f W,fun _ h => h,fun _ _ _ _ h => .inl h⟩
variable {x y : M.R} {s j : M.N}

omit [LinearOrder M.N] [Zero M.N] in
theorem rootAt {d : M.R} (e : G.col x G.zero = mother G s j d) : root G x = R5TRClosed.record G s j := by
  rw [root,e,mother,(R5TRBooks.sides G _ _).1]; rfl

theorem chosen (a : Start f facts) : ∃! q, Chosen G (rate f a.W) (closed f) q := by
  apply chooseBad G _ _ (ratePaid f a.W) (defined f) (fun _ h => h)
  obtain ⟨u,h⟩ := R5TRClosed.badClosed f facts a.w
  obtain ⟨v,t⟩ := G.of_bits (P:=fun i j => M.lower j (G.pair (G.col u i) (G.numeral G.zero)))
    (fun i j => (num j).mem ((G.col_def (Real.const _) (num i)).pair G (Real.const _)))
  have edge (i) : G.col (G.col v i) G.zero = G.col u i := by
    rw [show G.col v i = _ from M.real_ext (t i),(R5TRBooks.sides G _ _).1]
  have atI (i) : root G (G.col v i) = G.col u i := by
    obtain ⟨_,_,_,eq,_⟩ := h.1 i
    exact (rootAt ((edge i).trans eq)).trans eq.symm
  refine ⟨v,fun i => ⟨(atI i).symm ▸ h.1 i,?_⟩,?_⟩
  · obtain ⟨_,_,_,eq,_⟩ := h.1 i
    exact ⟨_,_,_,(edge i).trans eq⟩
  intro i
  change (R5TRClosed.pool f).lt (root G _) (root G _)
  rw [atI,atI]; exact h.2 i

/-- Membership in the one chosen stream and strict physical comparison
are exactly the two obligations behind the closed `Below`. -/
theorem below_iff (a : Start f facts) (pair : ClosedPair f x y) :
    Below G (rate f a.W) (closed f) x y ↔
      (∃ i, root G y = root G (G.col (chosen a).choose i)) ∧
      (R5TRClosed.pool f).lt (root G x) (root G y) := by
  constructor
  · intro bound
    obtain ⟨i,⟨_,_,_,_,e,g⟩,l⟩ := bound _ (chosen a).choose_spec.1
    have eq := (rootAt e).trans (rootAt g).symm
    exact ⟨⟨i,eq⟩,eq.symm ▸ l⟩
  rintro ⟨⟨i,eq⟩,l⟩ v pick
  rw [←(chosen a).unique (chosen a).choose_spec.1 pick]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,e,_⟩ := pair
  obtain ⟨_,_,_,g⟩ := ((chosen a).choose_spec.1.1.1 i).2
  obtain ⟨rfl,rfl,_⟩ := motherInj ((rootAt e).symm.trans (eq.trans (rootAt g)))
  rw [eq] at l
  exact ⟨i,⟨_,_,_,_,e,g⟩,l⟩
end
end R5TRJoined
