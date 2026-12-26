import R5TRHigherRoute
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRHigher
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres
noncomputable section
variable {M : Model} {G : Ground M}

variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {f : Frame path R} {B : Table G} {C : Run G} {n : ℕ}
  {D : Frozen G} {A : Axis M} {s t x y b : M.R}
namespace Run
variable {W : Window G} {F : M.F} {facts : Facts M} {q tok α : M.R}
open R5TRTerminal

/-- Recover the *current* slot under the same time, column and log. -/
theorem endSlot (a : Fields W F f facts B α) (chart : Chart G (R5TRFibres.axis W) (Update f) F)
    (h : Book f B C D A n) (u : (C.fibres.row C.top).has x) (rel : M.F) :
    ∃ s b d, x = name G s b (limit R (B.columns x)) d ∧
      ((fullTarget f (axisPaid W) F (grade G n) rel).row α).has (name G s b (C.cut C.top x) d) := by
  obtain ⟨dx,t⟩ := mem h h.endAt u
  obtain ⟨s,b,e,ex,col⟩ := h.base.source x dx.1.1
  have mx : G.col x G.zero = mother G s b e :=
    (congrArg (fun t => G.col t G.zero) ex).trans (aliasMother G _ _ _ _)
  have w := a.writes x dx.1.1
  rw [mx] at w
  obtain ⟨β,k,y⟩ := w
  obtain ⟨_,L,U,Y,z,eq⟩ := chartRegistered chart k y
  obtain ⟨rfl,rfl,rfl⟩ := motherInj eq
  obtain ⟨p,H,v,r⟩ := Table.read h.base.toLetters t
  have g : Head f (grade G n) s (R.M.atIndex U L) (C.cut C.top x) p H := by
    refine ⟨_,col,(h.stop _ dx).symm,?_⟩
    rw [drop_read facts]; exact v
  obtain ⟨atj,high,low⟩ := head_spec f facts g
  have align := (a.query x p dx.1.1).mp r
  rw [mx] at align
  refine ⟨_,_,_,ex,(fullAt (axisPaid W) chart _ _ _ _).mpr
    ⟨_,_,_,_,_,⟨β,k,y⟩,⟨⟨p,H,atj,high⟩,?_⟩,(label W f facts z atj).mp align,rfl⟩⟩
  rintro i l ⟨k,K,j,b⟩
  exact b (low _ _ _ l j)

/-- On this same-grade presentation both domains are empty. This proof uses
only the physical terminal slot, not a descending witness or transfer. -/
theorem endEq (a : Fields W F f facts B (G.pair q tok))
    (chart : Chart G (R5TRFibres.axis W) (Update f) F)
    (h : Book f B C D A n) (r : ∀ i, (T f D (axisPaid W) F n).Offer (G.col q i)) {rel : M.F}
    (cmp : ∀ x y, B.lt x (C.cut C.top x) y (C.cut C.top y) ↔ G.edge rel (G.pair q tok) (G.pair x y)) :
    C.fibres.row C.top = (fullTarget f (axisPaid W) F (grade G n) rel).row (G.pair q tok) := by
  have empty := noSameGrade D facts chart r tok
  apply axisEq
  · intro x
    constructor
    · intro u
      obtain ⟨_,_,_,_,k⟩ := endSlot a chart h u rel
      exact (empty _ rel k).elim
    exact fun u => (empty _ rel u).elim
  intro x y
  have v := h.sheet _ h.endAt
  rw [v.retained,v.cmp]; exact cmp x y
end Run
end
end R5TRHigher
