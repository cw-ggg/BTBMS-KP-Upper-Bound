import R5TRRestoreLetter
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TRRestore
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open R5TRSplit
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window)
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) {D : Frozen G}
  {W : Window G} {F : M.F} {p q x y : M.R} {n : ℕ} {i a H b J j l r k s t d z : M.N}

open R5TRNeighbors
open R5TRPropagate (event limit Table)
variable {f} {tok u v γ α β : M.R}

def bareAt (R : RawModel M.pred) (G : Ground M) (x : M.R) := G.col x (two R) = stop G

def Aligned (R : RawModel M.pred) (D : Frozen G) (γ x u : M.R) :=
  G.col u R.zero = embed G (stop G) ∧
  ∀ t, Paired D γ (G.col x (index R (bareAt R G x) t)) (G.col u (R.S t))

variable (facts : Facts M)
local notation "A" => frozen W f facts

theorem aligned (c : Chart G (axis W) (Update f) F)
    (prev : ∃ β, Past W F p β ∧ (axis W).lt β γ) (mem : (axis W).has γ)
    (e : Names f γ p u a) (src : f.At s a j k H) (h : i < count R a H)
    (key : Key A R p a H (root R a H i) (root R a H (R.S i)) x)
    (reg : Registered f u) (eq : ∃ d, u = mother G s (addrAt R a j H i) d)
    (word : (A).Whole R u (addrAt R a j H i) (cropped R a H i) y) : Aligned R A γ x y := by
  have start := (laws R facts _ _ _ (R.S i)).1 h
  have pos := start.2.2 (by rw [R.s]; exact R.M.lt_next _)
  have g := R5TRSplit.frontAt R facts _ _ _ _ pos (not_lt.mpr (bounds facts h).2) start.2.1
  have test : bareAt R G x = (top R (body R a H i) = R.zero) := by
    refine propext ⟨fun hx => ?_,fun z => rawZero f facts key (g.2 z).1⟩
    by_contra ne
    exact apart G _ _ ((show G.col x (two R) = stop G from hx).symm.trans (rawOne f facts key (g.1 ne)))
  refine ⟨R5TRLastWord.start f word (R5TRLastWord.measure R facts _ _ _ R.zero).2.2.1,?_⟩
  rw [test]
  exact letter facts c prev mem e src h key reg eq word

include f in
theorem locate (hx : ∀ i, (colors D).has (G.col x i)) (same : price G x = price G y)
    (win : Words.wins G (colors D) x y i) :
    bareAt R G x = bareAt R G y ∧ ∃ t, i = index R (bareAt R G x) t := by
  have ne : G.col x i ≠ G.col y i := fun h => (colorsPaid D).order.irrefl _ (hx i) (by
    have g := win.2; rwa [←h] at g)
  simp only [price,R5TRSplit.initial,Ground.succ,Ground.zero,f.p.succ,f.p.zero] at same
  obtain ⟨a,g⟩ := G.pair_eq same
  obtain ⟨b,g⟩ := G.pair_eq g
  have c := (G.pair_eq g).1
  refine ⟨by unfold bareAt two; rw [c],?_⟩
  rcases view R i with rfl|⟨t,rfl⟩
  · exact (ne a).elim
  unfold index
  split
  · rcases view R t with rfl|⟨j,rfl⟩
    · exact (ne b).elim
    rcases view R j with rfl|⟨k,rfl⟩
    · exact (ne c).elim
    exact ⟨k,rfl⟩
  exact ⟨t,rfl⟩

include f in
theorem wins (hx : ∀ i, (colors D).has (G.col x i)) (same : price G x = price G y)
    (win : Words.wins G (colors D) x y i) (mem : D.names.has γ)
    (l : Aligned R D γ x u) (r : Aligned R D γ y v) :
    ∃ t, i = index R (bareAt R G x) t ∧ Words.wins G D.alphabet u v (R.S t) := by
  obtain ⟨eq,t,rfl⟩ := locate (f:=f) hx same win
  obtain ⟨o,a⟩ := l
  obtain ⟨p,b⟩ := r
  rw [←eq] at b
  refine ⟨t,rfl,?_,(preserves mem (a t) (b t)).2 win.2⟩
  intro j lt
  rcases view R j with rfl|⟨k,rfl⟩
  · exact o.trans p.symm
  apply (preserves mem (a k) (b k)).1
  apply win.1
  unfold index
  split
  · rw [←f.p.succ] at lt ⊢
    exact nextLt (nextLt lt)
  exact lt
end
end R5TRRestore
