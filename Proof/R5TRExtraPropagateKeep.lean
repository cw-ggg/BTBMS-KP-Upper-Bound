import R5TRExtraPropagateActual
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
namespace R5TRExtraPropagate
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks
open R5TRSibling (AtName Chain dictionary)
open R5TRExtraOrder (Back)
open R5WCode
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {F H C : M.F} {W : Window G} {q tok p b d t y x s : M.R} {i j k : M.N}
  {X : Type} {Γ : Ctx M X}

open R5TRExtraStart
variable {facts : Facts M} (A : Port.R5TRAssembly.Start f facts)
local notation "σ" => stamp G (G.pair q tok)

/-- 保留位从实际重算的选择格产生。允许同一全槽母号重复出现。 -/
theorem keepAt (hs : (old G).has s) : G.edge A.H (G.pair s σ) (R5TRClock.stop G) ↔
    G.edge (tokens A.W A.F) q tok ∧ Family A.W A.H s q := by
  rw [Core.R5TRBooks.flag A.chart hs (.inr (stamped A.W _))]
  constructor
  · rintro ⟨⟨q',tok',e,t,h⟩,_⟩
    obtain ⟨rfl,rfl⟩ := G.pair_eq (G.pair_eq e).2
    refine ⟨t,fun i => ?_⟩
    obtain ⟨b,x,k,_,v,g⟩ := h i
    exact ⟨x,v,b,k,g⟩
  rintro ⟨t,h⟩
  have a := R5TRPropagate.paid G A.w
  have p : Unary (M:=M) (fun r => (r = s ∨ (old G).lt r s) → Keep A.W A.F A.H r σ) :=
    fun r => ((Simple.eqR r (Term.const _)).or (a.low.lt r (Term.const _))).imp
      (keepLow A.W A.F A.w (Term.const _) (real r) (Real.const _))
  refine a.wf.simple G.low (p (realId M)) ?_ s hs (.inl rfl)
  intro r hr ih l
  refine ⟨⟨q,tok,rfl,t,?_⟩,?_⟩
  · intro i
    obtain ⟨x,e,d⟩ := h i
    have g : InUnion A.W A.H r x := by
      rcases l with rfl|l
      · exact d
      exact (Core.R5TRBooks.selectedBefore A.chart hs ((selectedAt ..).mpr d)).2 _ hr l
    obtain ⟨y,v,k⟩ := g
    obtain ⟨_,z,j,n,rfl⟩ := (Core.R5TRBooks.read A.chart hr v x).mp k
    have row := j.1.1 n
    exact ⟨y,_,v,earlier (back A.writes) t e ((eqTag A row.1.1).mp row.2),e,k⟩
  intro u hu lt
  apply (Core.R5TRBooks.flag A.chart hu (.inr (stamped A.W _))).mpr
  exact ih _ hu lt (.inr (l.elim (fun e => e ▸ lt) (fun v => a.order.trans _ _ _ hu hr hs lt v)))

theorem familyAtEnd : Family A.W A.H (last G) q ↔ ∀ i, M.upper (Register.mom G q i) A.U := by
  constructor
  · intro h i
    obtain ⟨x,e,g⟩ := h i
    have v := (selectedAt A.W A.H _ _).mpr g
    obtain ⟨⟨_,_,_,_,u,_⟩,_⟩ := (domainAt ..).mp
      (Core.R5TRBooks.selectedBefore A.chart (endHere G) v).1
    rw [u,aliasMother] at e
    rw [u] at v
    rw [←e]
    exact (mothersAt ..).mpr ⟨_,v⟩
  intro h i
  obtain ⟨j,g⟩ := (mothersAt A.W A.H _).mp (h i)
  exact ⟨_,(sides G _ (G.numeral j)).1,(selectedAt ..).mp g⟩

theorem keptAll : (∀ s, (old G).has s → G.edge A.H (G.pair s σ) (R5TRClock.stop G)) ↔
    G.edge (tokens A.W A.F) q tok ∧ ∀ i, M.upper (Register.mom G q i) A.U := by
  rw [←familyAtEnd,←keepAt A (endHere G)]
  refine ⟨fun h => h _ (endHere G),fun h r hr => ?_⟩
  rcases R5TRPropagate.view G hr with rfl|⟨n,l,rfl⟩
  · exact h
  exact ((Core.R5TRBooks.flag A.chart (endHere G) (.inr (stamped A.W _))).mp h).2 _ hr (prior G n l)

theorem keptUnique (h : ∀ i, M.upper (Register.mom G q i) A.U) :
    ∃! t, ∀ s, (old G).has s → G.edge A.H (G.pair s (stamp G (G.pair q t))) (R5TRClock.stop G) := by
  obtain ⟨t,u,z⟩ := R5TRAssembly.Request.grant G A.W A.F (t:=q) (fun i => A.written _ (h i))
  exact ⟨t,(keptAll A).mpr ⟨u,h⟩,fun _ g => z _ ((keptAll A).mp g).1⟩
end
end R5TRExtraPropagate
