import R5TRPropagateLate
import R5TRPropagateEntrance

/-! A single named retention table for the fixed presentation, and a
specialization of Frame.Physical to the first positive entrance. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5TRPropagate
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local R5TRClock R5AdmissibleDomain
open R5TRAlignment R5UpperSeeds OneY.PairPTO.ACA
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} (W : Window G)
namespace Register
variable (J : Register G)

/-- A concrete issuance test. A trivial request eligibility condition at
the bottom is deliberately not used to infer that a fibre is bad. -/
def Issue (q α : M.R) := (∃ token, α = G.pair q token) ∧ J.Above W q α ∧
  ∀ s, J.cuts.has s → ∀ i, ∃ b, J.atCut s (mom G q i) b ∧ W.signs.lt b α

theorem lowIssue (d : Paid J.cuts) : Binary (M:=M) (J.Issue W) := by
  intro _ _ _ _ a b
  refine Simple.and (exR ?_) (Simple.and (allN ?_) (allR ?_))
  · exact fun _ z _ r => (real (z.real b)).eq ((real (z.real a)).pair G (real r))
  · intro _ _ _ p _ u
    refine allN ?_
    intro _ _ _ r _ t
    have k := p.trans r
    exact (J.low (momLow (real (k.real a)) (num (r.num u))) (num t)).binary
      (real (k.real b)) W.well.low.lt
  intro _ _ _ p _ s
  refine (d.low.has s).imp (allN ?_)
  intro _ _ _ l _ u
  refine exR ?_
  intro _ _ _ r _ t
  have z := l.trans r
  have k := p.trans z
  exact ((real (z.real s)).edge G ((momLow (real (k.real a)) (num (r.num u))).pair G (real t))
    (Term.const _)).and (W.well.low.lt t (k.real b))

def retained (d : Paid J.cuts) := (binary_family G (J.lowIssue W d)).choose

theorem retainedAt (d : Paid J.cuts) (q α : M.R) :
    G.edge (J.retained W d) q α ↔ J.Issue W q α :=
  (binary_family G (J.lowIssue W d)).choose_spec q α

structure Laws (selected : M.F) : Prop where
  paid : Paid J.cuts
  last : J.cuts.has J.endCut
  top : ∀ s, J.cuts.has s → s = J.endCut ∨ J.cuts.lt s J.endCut
  final : ∀ x, M.upper x selected → ∃ b, J.atCut J.endCut x b
  previous : ∀ t x b, J.cuts.has t → J.atCut t x b →
    ∀ s, J.cuts.has s → J.cuts.lt s t → ∃ c, J.atCut s x c
  frozen : ∀ s x b, J.cuts.has s → J.atCut s x b → ∃ i, J.history x i = b

variable {J}

theorem reuse {selected : M.F} (h : J.Laws selected) (q : M.R)
    (sel : ∀ i, M.upper (mom G q i) selected) :
    ∃ token, G.edge (J.retained W h.paid) q (G.pair q token) := by
  obtain ⟨token,t⟩ := J.above W q
  refine ⟨token,(J.retainedAt W h.paid q _).mpr ⟨⟨token,rfl⟩,t,?_⟩⟩
  intro s hs i
  obtain ⟨a,b⟩ := h.final _ (sel i)
  have earlier : ∃ c, J.atCut s (mom G q i) c := by
    rcases h.top s hs with rfl|l
    · exact ⟨_,b⟩
    exact h.previous _ _ _ h.last b _ hs l
  obtain ⟨c,u⟩ := earlier
  obtain ⟨j,rfl⟩ := h.frozen _ _ _ hs u
  exact ⟨_,u,t i j⟩

theorem late {T : Rows G} (h : J.Laws T.selected) (q : M.R) (r : T.Request q) :
    ∃ α, G.edge (J.retained W h.paid) q α := by
  have sel (i) : M.upper (mom G q i) T.selected := by
    obtain ⟨x,j,k,e,b⟩ := r.1.1 i
    rw [mom,b,(Rows.fields _ _ _).2]; exact e.1
  obtain ⟨_,u⟩ := reuse W h q sel
  exact ⟨_,u⟩

/-- The chosen mother is the first coordinate of the static alias.
The output sign is read at the same cut of the same table. -/
structure Roster (J : Register G) (D : Table G) (S : M.F) : Prop where
  cuts : J.cuts = old G
  top : J.endCut = last G
  recorded : ∀ s m b, (old G).has s → (J.atCut s m b ↔
    ∃ j, G.edge D.selected s (G.pair m (G.numeral j)) ∧
      G.edge (D.labels s) (G.pair m (G.numeral j)) b)
  final : ∀ m, M.upper m S → ∃ j, G.edge D.selected (last G) (G.pair m (G.numeral j))
  selected : ∀ s x, (old G).has s → G.edge D.selected s x →
    D.X s x ∧ ∃ b, G.edge (D.labels s) x b
  frozen : ∀ s m j b, (old G).has s → G.edge D.selected s (G.pair m (G.numeral j)) →
    G.edge (D.labels s) (G.pair m (G.numeral j)) b → ∃ k, J.history m k = b

theorem rosterLaws (w : HasW G) {D : Table G} {S : M.F} (h : Roster J D S) : J.Laws S := by
  constructor
  · rw [h.cuts]; exact paid G w
  · rw [h.cuts,h.top]; exact endHere G
  · rw [h.cuts,h.top]
    intro s hs
    rcases view G hs with e|⟨n,b,rfl⟩
    · exact .inl e
    exact .inr (prior G _ _)
  · rw [h.top]
    intro x v
    obtain ⟨j,p⟩ := h.final _ v
    obtain ⟨b,u⟩ := (h.selected _ _ (endHere G) p).2
    exact ⟨b,(h.recorded _ _ _ (endHere G)).mpr ⟨j,p,u⟩⟩
  · rw [h.cuts]
    intro t x b ht e s hs l
    obtain ⟨j,r,v⟩ := (h.recorded _ _ _ ht).mp e
    have a := (h.selected _ _ ht r).1.2 _ hs l
    obtain ⟨c,g⟩ := (h.selected _ _ hs a).2
    exact ⟨c,(h.recorded _ _ _ hs).mpr ⟨j,a,g⟩⟩
  rw [h.cuts]
  intro s x b hs e
  obtain ⟨j,t,u⟩ := (h.recorded _ _ _ hs).mp e
  exact h.frozen s x j b hs t u

end Register

/-- One model-internal chart for all old fibres. Only the signature index
varies in a route. In particular the price and all frozen data are shared. -/
structure ChartData (D : Table G) where
  signs : M.F
  pools : Pools G
  labels : ∀ s x b, G.edge (D.labels s) x b ↔ G.edge signs (G.pair s x) b
  full : ∀ s b, (D.full s).row b = pools.row (G.pair s b)

def cutFamily (P : Pools G) (α : M.R) : Pools G :=
  let extract := fun F => (binary_family G (E:=fun s x => G.edge F (G.pair s α) x)
    (fun a b => ((real a).pair G (Real.const _)).edge G (real b) (Term.const _))).choose
  ⟨extract P.carrier,extract P.relation⟩

def focus {D : Table G} (c : ChartData D) (α : M.R) :=
  {D with α := α, fibres := cutFamily c.pools α}

theorem focusAt {D : Table G} (c : ChartData D) (α s : M.R) :
    (focus c α).fibres.row s = (D.full s).row α := by
  rw [c.full]
  have e (F : M.F) := (binary_family G (E:=fun s x => G.edge F (G.pair s α) x)
    (fun a b => ((real a).pair G (Real.const _)).edge G (real b) (Term.const _))).choose_spec
  change Axis.mk _ _ = Axis.mk _ _
  congr 1
  · exact funext fun x => propext (e c.pools.carrier s x)
  exact funext fun x => funext fun y => propext (e c.pools.relation s (G.pair x y))


variable [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}
    {m : ℕ} {path : R5TRClock.Path m G} (f : Frame path R)

/-- Only the physical residual fields of grade one remain. The same
signature, price and cuts must be used on each particular book. -/
structure FirstGrade (T : Rows G) where
  reg : Register G
  data : Table G
  roster : Register.Roster reg data T.selected
  chart : ChartData data
  names : data.names = W.signs
  bottom : Pools G
  target : Pools G
  sources : f.Certified 0 T
  readback : ∀ q, T.Request q → bottom.bad q
  tables : ∀ q α, T.Request q → reg.Issue W q α → Table.Book f (focus chart α) ∧
      (data.full (event G G.zero false)).row α = bottom.row q ∧
      (data.full (last G)).row α = target.row α
  locate : ∀ q α t, T.Request q → reg.Issue W q α → (target.row α).has t →
    ∃ j, f.Hit (G.col q j) t

variable {f W}

def physical (facts : Facts M) (w : HasW G) {T : Rows G} (v : FirstGrade W f T) :
    f.Physical 0 T where
  bottom := v.bottom
  target := target f v.target
  retained := v.reg.retained W (Register.rosterLaws w v.roster).paid
  sources := v.sources
  readback := v.readback
  late := Register.late W (Register.rosterLaws w v.roster)
  routes := by
    intro q α r e
    obtain ⟨h,b,l⟩ := v.tables q α r ((v.reg.retainedAt W (Register.rosterLaws w v.roster).paid q α).mp e)
    exact ⟨Table.route facts w h ((focusAt v.chart α _).trans b)
      (Table.entire facts h ((focusAt v.chart α _).trans l)) (v.readback _ r)⟩
  locate := fun q α t r e a => v.locate q α t r ((v.reg.retainedAt W (Register.rosterLaws w v.roster).paid q α).mp e)
    ((targetAt f v.target α t).mp a).1
  entrance := fun α t a => survives f facts ((targetAt f v.target α t).mp a).2

end
end R5TRPropagate
