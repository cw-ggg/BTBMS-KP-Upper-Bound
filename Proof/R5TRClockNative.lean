import R5TRClockBridge
import R5UpperSeedsTrajectory

/-! External seed bound and terminal contradiction. The forest
interpretation and the local propagation obligations are explicit. -/
set_option autoImplicit false
namespace R5TRClock
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local R5AdmissibleDomain R5UpperSeeds
open OneY.PairPTO.ACA (lessIndex indexOf)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ}

/-- Keep the same real and all internal times in the original model. -/
structure Path (m : ℕ) (G : Ground M) where
  state : M.N → M.N
  graph : M.R
  reads : ∀ i x, M.lower (G.pack i x) graph ↔ state i = x
  initial : state G.zero = OmegaY.PTO.Sentence.num G.ar.raw (start m)
  moves : ∀ i, ∃ n, M.pred (indexOf moveCode) (G.pack (state i) n) (state (G.succ i))

structure LastRows (G : Ground M) where
  mothers : Axis M
  tie : Axis M
  bottom : Pools G
  target : Pools G
  retained : M.F

/-- Terminal readback uses the chosen list of actual mothers without
restricting the ranges. A real residual parent requires a surviving slot. -/
structure LastLaws (v : Readings G) (m : ℕ) (L : LastRows G) : Prop where
  tie : Paid L.tie
  support : ∀ x, L.mothers.has x → L.tie.has x
  lower : L.mothers.Defined
  survives : Bad G L.mothers
  readback : ∀ q, Chosen G L.tie L.mothers q → L.bottom.bad q
  late : ∀ q, Chosen G L.tie L.mothers q → ∃ α, G.edge L.retained q α
  route : ∀ q α, Chosen G L.tie L.mothers q → G.edge L.retained q α →
    Nonempty (Route G (L.bottom.row q) (L.target.row α))
  remaining : ∀ q α x, Chosen G L.tie L.mothers q → G.edge L.retained q α →
    (L.target.row α).has x → ∃ i a, ¬ M.pred lessIndex (v.level (v.height i a))
      (OmegaY.PTO.Sentence.num G.ar.raw m)

def Cap (m : ℕ) (v : Readings G) := ∀ i a, ¬ M.pred lessIndex
  (OmegaY.PTO.Sentence.num G.ar.raw (m-1)) (v.level (v.height i a))

theorem terminal {v : Readings G} {L : LastRows G} (hm : 2 ≤ m) (cap : Cap m v)
    (h : LastLaws v m L) : False := by
  obtain ⟨q,b,_⟩ := chooseBad G _ _ h.tie h.lower h.support h.survives
  obtain ⟨α,t⟩ := h.late _ b
  obtain ⟨route⟩ := h.route _ _ b t
  obtain ⟨d,s⟩ := route.carry (h.readback q b)
  obtain ⟨i,a,r⟩ := h.remaining _ _ _ b t (s.1 G.zero)
  apply cap i a
  have eq : OmegaY.PTO.Sentence.num G.ar.raw m =
      G.succ (OmegaY.PTO.Sentence.num G.ar.raw (m-1)) := by
    cases m with
    | zero => omega
    | succ k => rfl
  rw [eq] at r
  exact (G.ar.succ _ _).mp r

/-- A finite list of obligations about a fixed seed, with the initial
state already at R₁. Each grade is only required on the actual prefix. -/
structure Interpretation (path : Path m G) where
  readings : Readings G
  same : readings.state = path.state
  plan : Plan G
  entrance : Stage G
  last : Stage G → LastRows G

/-- Physical obligations for the actual new colour at i+1. The old
routes use only pair preservation, without a global transfer premise. -/
structure Layer (v : Readings G) (i : ℕ) (T : Rows G) where
  bottom : Pools G
  target : Pools G
  retained : M.F
  returns : M.F
  residual : M.F
  readback : ∀ q, T.Request q → bottom.bad q
  late : ∀ q, T.Request q → ∃ α, G.edge retained q α
  routes : ∀ q α, T.Request q → G.edge retained q α →
    Nonempty (Route G (bottom.row q) (target.row α))
  locate : ∀ q α t, T.Request q → G.edge retained q α → (target.row α).has t →
    ∃ j, G.edge returns (G.col q j) t
  entrance : ∀ α t, (target.row α).has t →
    ∃ j, G.edge residual t (G.numeral j) ∧
      ¬ M.pred lessIndex j (OmegaY.PTO.Sentence.num G.ar.raw (i+1))
  aligned : v.Aligned T returns residual (OmegaY.PTO.Sentence.num G.ar.raw (i+1))

def Layer.receipt {v : Readings G} {i : ℕ} {T : Rows G} (L : Layer v i T)
    (f : v.Falls) : Passage T :=
  passage _ _ _ _ _ _ L.readback L.late L.routes L.locate L.entrance v f L.aligned

structure Laws {path : Path m G} (J : Interpretation path) : Prop where
  cap : Cap m J.readings
  falls : J.readings.Falls
  names : Paid J.plan.names
  initial : Paid J.entrance.colors
  step : ∀ i, i < m-1 → ∀ s, J.plan.Done J.entrance i s → Paid s.colors →
    (J.plan.rows i s).FiniteRows ∧ Nonempty (Layer J.readings i (J.plan.rows i s)) ∧
    Lower (M:=M) (J.plan.rule i s)
  finish : ∀ s, J.plan.Done J.entrance (m-1) s → Paid s.colors →
    LastLaws J.readings m (J.last s)

theorem stopPath (hm : 2 ≤ m) (sch : RealClock.Scheme G) (w : HasW G)
    {path : Path m G} {J : Interpretation path} (h : Laws J) : False := by
  obtain ⟨s,d,a⟩ := J.plan.through sch w (m-1) J.entrance h.names h.initial (by
    intro i l s d b
    obtain ⟨r,⟨L⟩,k⟩ := h.step i l s d b
    exact ⟨r,⟨L.receipt h.falls⟩,k⟩)
  exact terminal hm h.cap (h.finish s d a)

theorem conditionalPerSeed (forest : ∀ m, 2 ≤ m → ∀ (M : Model) (G : Ground M),
    RealClock.Scheme G → HasW G → Facts M → ∀ path : Path m G, ∃ J : Interpretation path, Laws J) :
    PerSeed := by
  apply R5UpperSeeds.fromNative
  rintro m hm M G sch w facts ⟨f,u,a,b,c⟩
  obtain ⟨_,h⟩ := forest m hm M G sch w facts ⟨f,u,a,b,c⟩
  exact stopPath hm sch w h

end
end R5TRClock
