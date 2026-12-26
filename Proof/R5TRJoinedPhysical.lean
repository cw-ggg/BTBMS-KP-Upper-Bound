import R5TRJoined
import R5TRJoinedPools
import R5TRAdvance
import R5TROldColumn
import R5TRCapSlice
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
open R5TRCursor (program)
open Request (allSlots)
open R5TRAdvance (NoSkip Caps)
variable {s : Stage G} {u : Program.State a s}

/-- Only a comparison on the original older row when it actually has a bad sequence. -/
def OldStrict (a : Start f facts) (q : M.R) :=
  ∀ γ u x, Located f q u x → (row a γ).has x → Bad G (row a γ) →
    ∀ y, OldPair f γ x y → (row a γ).has y → (row a γ).lt x y

theorem oldOfCovers (d : Actual a) (h : R5TROldColumn.OldCovers a.W a.F f facts) : OldStrict a q := by
  unfold OldStrict row Start.cmp
  rw [d.tail]
  exact fun _ _ _ _ hx _ _ pair hy => R5TROldColumn.physicalStrict facts a.writes h pair hx hy

structure BlocksAt (a : Start f facts) (q tok : M.R) : Prop where
  closedBound : ∀ u x y, Located f q u x → ClosedPair f x y → Below G (rate f a.W) (closed f) x y
  old : OldStrict a q
  read : Reads a (closed f) q tok

theorem bounds (d : Actual a) (fam : a.FamilyAt q) (t : G.edge (tokens a.W a.F) q tok)
    (h : BlocksAt a q tok) : Bounds a (rate f a.W) (closed f) q := by
  refine ⟨fun u x y l p => ⟨member p,h.closedBound u x y l p⟩,?_⟩
  intro γ u x y loc pair hx _
  have c := a.chart
  have first := here G G.zero false
  have adm := keepNow a.w a.writes c t first (a.back fam first)
  rw [d.price] at c
  exact R5TROldColumn.below facts a.writes c t (.inl adm) loc pair hx (h.old γ u x loc hx)

/-- One width-minimal closed stream suffices. The reindexing back to
`W.signs` is performed inside the model. -/
def InnerAt (a : Start f facts) := Nonempty (R5TRTerminal.Body G
  (R5TRTerminal.selected G (R5TRClosed.pool f) (R5TRClosed.shortChosen a).choose)
  (R5TRClosed.firstPool a))

theorem inner (h : InnerAt a) : Inner a :=
  fun _ v => ⟨R5TRClosed.onSigns a h.some v⟩

/-- The `Slice` component of the physical cover is supplied by `R5TRCapSlice`. -/
structure FiniteCuts (a : Start f facts) : Prop where
  steps : ∀ k x y b s r z, R5TRCapSlice.StepAt (W:=a.W) (f:=f) (k:=k) (x:=x) (y:=y)
    (s:=s) (r:=r) (a:=z) facts b
  support : ∀ k x y b s r z, R5TRCapSlice.SupportAt (W:=a.W) (f:=f) (k:=k) (x:=x) (y:=y)
    (s:=s) (r:=r) (a:=z) facts b

theorem FiniteCuts.caps (h : FiniteCuts a) (q tok : M.R) : R5TRPrice.Caps a.W a.F f facts q tok :=
  R5TRCapSlice.caps facts a.writes h.steps h.support

structure Physical (a : Start f facts) : Prop where
  finite : FiniteCuts a
  ordinary : ∀ i, i < m-1 → ∀ s (u : Program.State a s), (program a).Trace i s u →
    ∀ q, a.Offers i (a.mothersOf s) q → ∀ tok, G.edge (tokens a.W a.F) q tok →
      BlocksAt a q tok ∧ (0 < i → NoSkip u i q tok ∧ Caps u i q tok)
  inner : InnerAt a
  terminal : ∀ s (u : Program.State a s), (program a).Trace (m-1) s u →
    ∀ q, Chosen G a.P u.r.mothers q →
      (∀ w, (∀ i, R5TRLater.Spells a (G.col q i) (G.col w i)) →
        (∀ i, a.D.Lt (G.col w (G.succ i)) (G.col w i)) → Rebuild a q w) ∧
      ∀ tok, G.edge (tokens a.W a.F) (allSlots G q) tok →
        NoSkip u (m-1) (allSlots G q) tok ∧ Caps u (m-1) (allSlots G q) tok

theorem reduce (d : Actual a) (h : Physical a) : Residual a := by
  refine ⟨?_,inner h.inner,?_⟩
  · intro i hi s u tr q r tok t
    obtain ⟨blocks,step⟩ := h.ordinary i hi s u tr q r tok t
    have fam := a.family (u.r.sub u.projects) r
    refine ⟨⟨_,_,pool a.W facts,bounds d fam t blocks,blocks.read⟩,h.finite.caps _ _,?_⟩
    intro pos
    exact R5TRAdvance.exit tr d.tail d.price t (R5TRAdvance.offered r) (step pos).1 (step pos).2
  intro s u tr q v
  obtain ⟨later,test⟩ := h.terminal s u tr q v
  refine ⟨later,fun tok t => ⟨h.finite.caps _ _,?_⟩⟩
  obtain ⟨skip,caps⟩ := test tok t
  exact R5TRAdvance.exit tr d.tail d.price t (R5TRAdvance.final v) skip caps

def ForestInputs := ∀ m, 2 ≤ m → ∀ (M : Model) (G : Ground M),
  ∀ (sch : RealClock.Scheme G) (w : HasW G) (facts : Facts M) (path : R5TRClock.Path m G),
  ∀ [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R),
  Physical (Start.actual f facts w sch)

theorem inputs (h : ForestInputs) : Inputs := by
  intro n hn N K sch w facts path inst z R f
  exact reduce (actual f facts w sch) (h n hn N K sch w facts path f)

theorem upperPhysical (h : ForestInputs) : R5AdmissibleDomain.B (perSeed (inputs h)).globalWO <
    OmegaY.PTO.Gap.Thin.Bare.pto R5UpperEnumeration.UNamed := upper (inputs h)
end
end R5TRJoined
