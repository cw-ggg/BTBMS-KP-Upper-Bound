import R5TRFibresIssued
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRFibres
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback
noncomputable section
open R5TRPropagate R5WCode
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {G : Ground M} (W : Window G) (F : M.F)
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} (f : Frame path R) (D : Frozen G) (n : ℕ) (cmp : M.F)

theorem releaseOrigin (facts : Facts M) {q tok t p : M.R}
    (e : G.edge (issued W F f) (G.pair (G.pair q tok) p) t) :
    Origin f (issued W F f) q tok t := by
  obtain ⟨α,mother',z,_,_,⟨s,L,U,A,V,B,h,w,_,_,step,is⟩,r,i,b,d,h',_⟩ :=
    (released W F f _ _).mp e
  obtain ⟨rfl,rfl⟩ := G.pair_eq z
  rw [h',aliasMother] at w
  obtain ⟨rfl,rfl,rfl⟩ := motherInj w
  obtain ⟨q',tok',j,l,x,_,_,sig,seq,_,inside⟩ := sentOfStamp f is
  obtain ⟨rfl,rfl⟩ := G.pair_eq sig
  rw [h] at e
  exact ⟨j,_,_,l,_,x,_,_,_,seq,e,h',inside,(step_iff f facts _ _ _).mp step⟩

/-- A fresh representative only needs to be an emitted child. The actual
old write, physical containment, link and bottom membership are recovered. -/
structure Blocks (q tok : M.R) where
  letters : R5TRReadback.Letters G
  lists : letters.Lists (T f D (axisPaid W) F n) q
  cases : ∀ b, letters.classes.has b → letters.Earlier b ∨
    letters.Preserves b ((bottom W F f cmp).row q) ∧ ∀ t, letters.Used b t →
      ∃ p, G.edge (issued W F f) (G.pair (G.pair q tok) p) t

def Split := ∀ q, Presentation (T f D (axisPaid W) F n) q → ∀ tok, G.edge (tokens W F) q tok →
    Nonempty (Blocks W F f D n cmp q tok)

variable {W F f D n cmp}

def layout (facts : Facts M) (h : Split W F f D n cmp) :
    Layout f n (T f D (axisPaid W) F n) (bottom W F f cmp) where
  sources := D.sources f n _
  issued := issued W F f
  tokens := tokens W F
  localData := by
    intro q r
    obtain ⟨tok,u,_⟩ := grant W F r.1
    obtain ⟨b⟩ := h q r tok u
    refine ⟨tok,u,⟨b.letters,b.lists,fun a z => (b.cases a z).imp_right fun g => ⟨g.1,?_⟩⟩⟩
    intro t v
    obtain ⟨p,k⟩ := g.2 t v
    have o := releaseOrigin W F f facts k
    exact ⟨o,(bottomAt W F f cmp u _).mpr o⟩

theorem supply (facts : Facts M) (w : HasW G) (h : Split W F f D n cmp) :
    (T f D (axisPaid W) F n).FiniteRows ∧ f.Certified n (T f D (axisPaid W) F n) ∧
      ∀ q, (T f D (axisPaid W) F n).Request q → (bottom W F f cmp).bad q :=
  R5TRReadback.supply D f n _ _ _ facts w (layout facts h).localData

/-- The bottom stream carries actual writes and real first-query returns
strictly below the source grade. The two alias indices need not agree. -/
theorem stream (facts : Facts M) (w : HasW G) (h : Split W F f D n cmp) {q : M.R}
    (r : (T f D (axisPaid W) F n).Request q) :
    ∃ tok v, G.edge (tokens W F) q tok ∧
      Stream G ((bottom W F f cmp).row q).has ((bottom W F f cmp).row q).lt v ∧
      ∀ i, G.edge F (stamp G (G.pair q tok)) (G.col (G.col v i) G.zero) ∧
        Static f (G.col v i) ∧ ∃ j s b tag e col, G.col v i = name G s b tag e ∧
          program pr_column R (R.pair (f.p.stateAt s) b) = R.S col ∧
          G.edge (f.returns n) (G.col q j) (name G s b (program pr_skip R col) e) ∧
          ∃ y, G.edge f.residual (name G s b (program pr_skip R col) e) (G.numeral y) ∧
            M.pred lessIndex y (grade G n) := by
  obtain ⟨tok,v,u,k,z⟩ := witness w (layout facts h) q r
  refine ⟨tok,v,u,k,fun i => ?_⟩
  have o : Origin f (issued W F f) q tok (G.col v i) := z i
  have g := firstReturn f facts (D.sources f n _) r o
  obtain ⟨_,_,_,_,_,_,_,_,_,_,e,_⟩ := o
  obtain ⟨_,_,a,_,b,_,d⟩ := (released W F f _ _).mp e
  obtain ⟨rfl,_⟩ := G.pair_eq a
  exact ⟨b,d,g⟩

end
end R5TRFibres
