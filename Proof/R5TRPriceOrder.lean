import R5TRPriceCost
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRPrice
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks
open scoped R5WCode
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R)
  {X : Type} {Γ : Ctx M X}


/-- The occurrence code, including the frozen record, is the tie breaker.
Only written static aliases belong to the axis. -/
def priority (W : Window G) (F : M.F) (A : Axis M) : Axis M where
  has x := M.upper x (domain W F f)
  lt x y := cost f x < cost f y ∨ (cost f x = cost f y ∧ A.lt x y)

variable (W : Window G) (F : M.F) {A : Axis M}

theorem ordered (p : Paid A) (all : ∀ x, A.has x) : Paid (priority f W F A) := by
  constructor
  · constructor
    · exact fun x => Simple.elem x (Term.const _)
    intro _ _ _ _ a b
    simp only [priority,←R.less]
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
  let ok (y : M.R) := M.upper y (domain W F f) ∧ M.upper y D
  have low : Unary (M:=M) ok := fun y => (Simple.elem y (Term.const _)).and (Simple.elem y (Term.const _))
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

def fixed (G : Ground M) (w : HasW G) := (R5TRPropagate.whole G w).choose

def price (w : HasW G) := priority f W F (fixed G w)

theorem paid (w : HasW G) : Paid (price f W F w) :=
  ordered f W F (R5TRPropagate.whole G w).choose_spec.1 (R5TRPropagate.whole G w).choose_spec.2

theorem certified (w : HasW G) : Price W F f (price f W F w) := ⟨paid f W F w,fun _ h => h⟩

theorem tie (w : HasW G) {x y : M.R} (h : cost f x = cost f y) :
    (price f W F w).lt x y ↔ (fixed G w).lt x y := by
  simp only [price,priority,h,lt_self_iff_false,true_and,false_or]

end
end R5TRPrice
