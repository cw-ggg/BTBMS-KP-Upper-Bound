import R5TRNeighborsBalance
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
theorem closedAt (h : D.Whole R p a H x) : G.col x i = stop G ↔ raw R H i = R.zero := by
  rw [h]
  unfold Frozen.letter Ground.pack Ground.zero
  dsimp only
  rw [f.p.pack,f.p.zero]
  split
  · exact iff_of_true rfl ‹_›
  rename_i e
  refine iff_of_false ?_ e
  split <;> exact fun w => apart G _ _ w.symm

include f in
theorem synchronize (facts : Facts M) (h : D.Whole R p a H x) (g : D.Whole R q b J y)
    (eq : Words.same G x y d) (u : t ≤ width R H) (w : offset R H t ≤ d) :
    t ≤ width R J ∧ offset R H t = offset R J t := by
  have tr := transferEx facts R (P:=fun B z =>
    let i := B.right z
    let h := B.left (B.left z)
    let j := B.left (B.right (B.left z))
    let t := B.right (B.right (B.left z))
    ¬width B h < t → (i < offset B h t → (raw B h i = B.zero ↔ raw B j i = B.zero)) →
      ¬width B j < t ∧ offset B h t = offset B j t)
    (by dsimp only; track_pr) (by
      intro z
      unfold width offset raw
      action_std
      simp only [lPair,rPair]
      generalize U.left z = h
      generalize U.left (U.right z) = j
      generalize U.right (U.right z) = t
      rw [←encode_ofNat (α:=Expr) h,←encode_ofNat (α:=Expr) j]
      simp only [ofNat_encode,flatten,not_lt]
      by_cases e : Match (flat (ofNat Expr h).columns) (flat (ofNat Expr j).columns)
          (flat ((ofNat Expr h).columns.take t)).length
      · exact ⟨0,fun v _ => parse v e⟩
      unfold Match at e
      replace e := not_forall.mp e
      obtain ⟨i,u⟩ := e
      exact ⟨i,fun _ o => (u o).elim⟩) (R.pair H (R.pair J t))
  obtain ⟨i,e⟩ := tr
  simp only [R.left_pair,R.right_pair,not_lt] at e
  apply e u
  intro c
  rw [←closedAt f h,←closedAt f g,eq i (by rw [R.less]; exact c.trans_le w)]

theorem strictOffset (facts : Facts M) (u : t < r) (w : r ≤ width R H) :
    offset R H t < offset R H r := by
  have tr := transfer facts R (P:=fun B z =>
    let h := B.left z
    let t := B.left (B.right z)
    let r := B.right (B.right z)
    t < r → ¬width B h < r → offset B h t < offset B h r)
    (by dsimp only; track_pr) (by
      intro z
      unfold width offset
      action_std
      intro l e
      rw [concat _ l.le,List.length_append]
      have p := not_lt.mp e
      simp only [portion,TBMSY.Band.list_columns]
      rw [List.drop_eq_getElem_cons (by simp; exact ⟨l,l.trans_le p⟩)]
      simp [flat]) (R.pair H (R.pair t r))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr u (not_lt.mpr w)
end
end R5TRNeighbors
