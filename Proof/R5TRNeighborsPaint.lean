import R5TRNeighborsTint
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TRNeighbors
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


include f in
theorem paintZero (facts : Facts M) (h : recolor R G l (D.letter R p a H i) x)
    (v : raw R H i = R.zero) : x = stop G := by
  have c := h
  have e : D.letter R p a H i = stop G := by
    unfold Frozen.letter Ground.pack Ground.zero
    dsimp only
    rw [f.p.pack,f.p.zero,if_pos v]
  rw [e] at c
  exact ((changeAt D f facts l).one _ (.inl ⟨_,rfl,rfl⟩)).unique c (.inl ⟨_,rfl,rfl⟩)

include f in
theorem paintOne (facts : Facts M) (h : recolor R G l (D.letter R p a H i) x)
    (v : raw R H i = R.S R.zero) : x = embed G (stop G) := by
  have c := h
  have e : D.letter R p a H i = embed G (stop G) := by
    have t : program pr_token R (G.pack H i) = G.one := by
      unfold Ground.pack Ground.one Ground.succ Ground.zero
      rw [f.p.pack,f.p.succ,f.p.zero]; exact v
    unfold Frozen.letter
    dsimp only
    rw [t,if_neg (G.ar.succ_ne _),if_pos rfl]
  rw [e] at c
  exact ((changeAt D f facts l).one _ (.inr ⟨_,.inl ⟨_,rfl,rfl⟩,rfl⟩)).unique c
    (.inr ⟨_,_,rfl,rfl,.inl ⟨_,rfl,rfl⟩⟩)

include f in
theorem repaint (facts : Facts M) (u : l ≤ r) (h : Paint D R p a l H x) :
    Paint D R p a r (copy R a l r H) x := by
  intro i
  have pred (v : M.N) : v = R.zero ∨ ∃ n, R.S n = v := by
    have e := G.ar.pred v
    change v = G.zero ∨ ∃ n, G.succ n = v at e
    unfold Ground.zero Ground.succ at e
    rwa [f.p.zero,f.p.succ] at e
  have v := displace (R:=R) facts a l r H i
  obtain ⟨y,raw',_⟩ := (changeAt D f facts r).one _ (D.letterMem R p a (copy R a l r H) i)
  suffices G.col x i = y by rw [this]; exact raw'
  rcases pred (raw R H i) with c|⟨k,c⟩
  · rw [paintZero f facts (h i) c,paintZero f facts raw' ((v i).2.1 c)]
  rcases pred k with rfl|⟨n,rfl⟩
  · rw [paintOne f facts (h i) c.symm,paintOne f facts raw' ((v i).2.2.1 c.symm)]
  rw [pigmentAt f facts (h i) c.symm,pigmentAt f facts raw' ((v n).2.2.2 c.symm),tintEq f facts u]
end
end R5TRNeighbors
