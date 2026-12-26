import R5TRSplitWord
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

theorem opening (facts : Facts M) (e : i < width R H) : raw R H (offset R H i) = R.S R.zero := by
  have tr := transfer facts R (P:=fun B t => B.right t < width B (B.left t) →
      raw B (B.left t) (offset B (B.left t) (B.right t)) = B.S B.zero)
    (by track_pr) (by
      intro t
      unfold width raw offset
      action_std
      rw [←encode_ofNat (α:=Expr) (U.left t)]
      simp only [ofNat_encode,flatten]
      intro h
      generalize (ofNat Expr (U.left t)).columns = cs at *
      have e : flat cs = flat (cs.take (U.right t)) ++ flat (cs.drop (U.right t)) :=
        (congrArg flat (List.take_append_drop _ cs).symm).trans (List.flatMap_append ..)
      rw [e,List.getElem?_append_right le_rfl,Nat.sub_self,List.drop_eq_getElem_cons h]
      rfl) (R.pair H i)
  simp only [R.left_pair,R.right_pair] at tr
  exact tr e

include f in
theorem opener (facts : Facts M) (sw : Key D R q b J l u w) (e : i < width R (part R J l u)) :
    G.col w (offset R (part R J l u) i) = embed G (stop G) := by
  have g := opening facts e
  let k := offset R (part R J l u) i
  have t : program pr_token R (G.pack (part R J l u) k) = G.one := by
    unfold Ground.pack Ground.one Ground.succ Ground.zero
    rw [f.p.pack,f.p.succ,f.p.zero]
    exact g
  have a := sw k
  have d : D.letter R q b (part R J l u) k = embed G (stop G) := by
    unfold Frozen.letter
    dsimp only
    rw [t,if_neg (G.ar.succ_ne _),if_pos rfl]
  rw [d] at a
  exact ((changeAt D f facts l).one _ (.inr ⟨_,.inl ⟨_,rfl,rfl⟩,rfl⟩)).unique a
    (.inr ⟨_,_,rfl,rfl,.inl ⟨_,rfl,rfl⟩⟩)

include f in
/-- The shorter block ends immediately before another column of the
longer block. No comparison of the two successor parent numbers is used. -/
theorem prefixFirst (facts : Facts M) (h : l ≤ r) (e : r ≤ width R H)
    (h' : l ≤ u) (e' : u ≤ width R J) (eq : offset R H l = offset R J l)
    (sx : D.Whole R p a H x) (sy : Key D R p a H l r y)
    (sz : D.Whole R q b J z) (sw : Key D R q b J l u w)
    (ti : i < width R (part R J l u))
    (cut : len R (part R H l r) = offset R (part R J l u) i)
    (v : len R (part R H l r) ≤ len R (part R J l u))
    (d : Words.same G x z (offset R H r)) :
    Words.wins G (colors D) y w (len R (part R H l r)) := by
  rw [←((span R facts H l r i).2.2 (not_lt.mpr h) (not_lt.mpr e)).2.1] at d
  refine ⟨sameBefore f facts h e h' e' eq sx sy sz sw le_rfl v d,?_⟩
  rw [keyPadding f facts sy le_rfl,cut,opener f facts sw ti]
  exact .inl ⟨⟨_,rfl,rfl⟩,.inl ⟨_,.inl ⟨_,rfl,rfl⟩,rfl⟩⟩
end
end R5TRSplit
