import R5TRSplitKeys
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRSplit
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame
variable {M : Model} {G : Ground M} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {m : ℕ} {path : R5TRClock.Path m G} (f : Frame path R)
  {D : Frozen G} {p x y q z w : M.R} {a H l r b J u i : M.N}

theorem addLt (facts : Facts M) (k : M.N) (lt : i < u) : add R k i < add R k u := by
  have t := transfer facts R (P:=fun B t => B.left (B.right t) < B.right (B.right t) →
    add B (B.left t) (B.left (B.right t)) < add B (B.left t) (B.right (B.right t)))
    (by track_pr) (by intro j; unfold add; action_std; omega) (R.pair k (R.pair i u))
  simp only [R.left_pair,R.right_pair] at t
  exact t lt

include f in
theorem sameBefore (facts : Facts M) (h : l ≤ r) (e : r ≤ width R H)
    (h' : l ≤ u) (e' : u ≤ width R J) (eq : offset R H l = offset R J l)
    (sx : D.Whole R p a H x) (sy : Key D R p a H l r y)
    (sz : D.Whole R q b J z) (sw : Key D R q b J l u w)
    (t : i ≤ len R (part R H l r)) (v : i ≤ len R (part R J l u))
    (d : Words.same G x z (add R (offset R H l) i)) : Words.same G y w i := by
  intro j g
  rw [R.less] at g
  have k := d (add R (offset R H l) j) (by rw [R.less]; exact addLt facts _ g)
  have c := translate f facts h e sx sy (g.trans_le t)
  have c' := translate f facts h' e' sz sw (g.trans_le v)
  rw [←eq,←k] at c'
  exact ((changeAt D f facts l).one _ (by rw [sx]; exact D.letterMem ..)).unique c c'

include f in
theorem insideFirst (facts : Facts M) (h : l ≤ r) (e : r ≤ width R H)
    (h' : l ≤ u) (e' : u ≤ width R J) (eq : offset R H l = offset R J l)
    (sx : D.Whole R p a H x) (sy : Key D R p a H l r y)
    (sz : D.Whole R q b J z) (sw : Key D R q b J l u w)
    (t : i < len R (part R H l r)) (v : i < len R (part R J l u))
    (d : Words.wins G D.alphabet x z (add R (offset R H l) i)) : Words.wins G (colors D) y w i := by
  have c := translate f facts h e sx sy t
  have c' := translate f facts h' e' sz sw v
  rw [←eq] at c'
  refine ⟨sameBefore f facts h e h' e' eq sx sy sz sw t.le v.le d.1,?_⟩
  exact (changeAt D f facts l).strict _ _ _ _ (by rw [sx]; exact D.letterMem ..)
    (by rw [sz]; exact D.letterMem ..) c c' d.2

include f in
theorem keyPadding (facts : Facts M) (sy : Key D R p a H l r y)
    (t : len R (part R H l r) ≤ i) : G.col y i = stop G := by
  obtain ⟨v,g,_⟩ := D.existsWhole R p a (part R H l r)
  have k := D.padded f facts g (i:=i) (by rw [R.less]; exact not_lt.mpr t)
  rw [g] at k
  have c := sy i
  rw [k] at c
  exact ((changeAt D f facts l).one (stop G) (.inl ⟨_,rfl,rfl⟩)).unique c (.inl ⟨_,rfl,rfl⟩)

include f in
theorem equalPiece (facts : Facts M) (h : l ≤ r) (e : r ≤ width R H)
    (h' : l ≤ u) (e' : u ≤ width R J) (eq : offset R H l = offset R J l)
    (sx : D.Whole R p a H x) (sy : Key D R p a H l r y)
    (sz : D.Whole R q b J z) (sw : Key D R q b J l u w)
    (t : len R (part R H l r) = len R (part R J l u))
    (d : Words.same G x z (offset R H r)) : y = w := by
  by_contra ne
  obtain ⟨j,_,b⟩ := Words.first G ne
  rw [←((span R facts H l r j).2.2 (not_lt.mpr h) (not_lt.mpr e)).2.1] at d
  rcases lt_or_ge j (len R (part R H l r)) with q|q
  · exact b (sameBefore f facts h e h' e' eq sx sy sz sw le_rfl t.le d _ (by rw [R.less]; exact q))
  exact b ((keyPadding f facts sy q).trans (keyPadding f facts sw (t.ge.trans q)).symm)
end
end R5TRSplit
