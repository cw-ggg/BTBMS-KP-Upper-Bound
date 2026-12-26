import R5TRNeighborsParse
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

theorem firstParent (facts : Facts M) (e : t < width R H) (u : ¬parentAt R H t = R.zero) :
    raw R H (R.S (offset R H t)) = R.S (R.S (parentAt R H t)) := by
  have tr := transfer facts R (P:=fun B z =>
    let H := B.left z
    let t := B.right z
    t < width B H → ¬parentAt B H t = B.zero →
      raw B H (B.S (offset B H t)) = B.S (B.S (parentAt B H t)))
    (by dsimp only; track_pr) (by
      intro z
      unfold width parentAt readCol raw offset
      action_std
      rw [←encode_ofNat (α:=Expr) (U.left z)]
      simp only [ofNat_encode,flatten]
      intro l
      generalize ofNat Expr (U.left z) = A at *
      generalize U.right z = i at *
      have v : flat A.columns = flat (A.columns.take i) ++ flat (A.columns.drop i) :=
        (congrArg flat (List.take_append_drop _ A.columns).symm).trans (List.flatMap_append ..)
      rw [v,List.getElem?_append_right (by omega),Nat.succ_eq_add_one,Nat.add_sub_cancel_left,
        List.drop_eq_getElem_cons l]
      simp only [lead,List.getElem?_eq_getElem l,Option.getD_some,flat,List.flatMap_cons,spooled]
      cases A.columns[i].entries <;> simp [spool]) (R.pair H t)
  simp only [R.left_pair,R.right_pair] at tr
  exact tr e u

include f in
theorem readOpen (facts : Facts M) (h : D.Whole R p a H x) (e : t < width R H) :
    G.col x (offset R H t) = embed G (stop G) := by
  have u : program pr_token R (G.pack H (offset R H t)) = G.one := by
    unfold Ground.pack Ground.one Ground.succ Ground.zero
    rw [f.p.pack,f.p.succ,f.p.zero]; exact opening facts e
  rw [h]
  unfold Frozen.letter
  dsimp only
  rw [u,if_neg (G.ar.succ_ne _),if_pos rfl]

abbrev field (R : RawModel M.pred) (k a : M.N) := program Frozen.pr_diff R (R.pair k (owner R a))

include f in
theorem readParent (facts : Facts M) (h : D.Whole R p a H x) (e : t < width R H)
    (u : owner R a ≤ parentAt R H t) : G.col x (R.S (offset R H t)) =
    embed G (embed G (embed G (G.numeral (field R (parentAt R H t) a)))) := by
  have nz : R.zero < owner R a := by rw [owner,R.z,R.s]; exact (R.M.zero _).trans_lt (R.M.lt_next _)
  have v := firstParent facts e (nz.trans_le u).ne'
  have diff (n) : program Frozen.pr_diff R (R.pair (R.S (R.S n)) (R.S (R.S R.zero))) = n :=
    transfer facts R (P:=fun B z => program Frozen.pr_diff B
      (B.pair (B.S (B.S z)) (B.S (B.S B.zero))) = z) (by track_pr) (by intro z; action_std; omega) n
  have ne (n) : R.S n ≠ R.zero := by
    rw [R.z,R.s]; exact ((R.M.zero _).trans_lt (R.M.lt_next _)).ne'
  rw [h]
  unfold Frozen.letter Ground.one Ground.pack Ground.succ Ground.zero
  dsimp only
  unfold raw at v
  rw [f.p.pack,f.p.succ,f.p.zero,v,if_neg (ne _),if_neg (fun p => ne _ (R.succ_injective p)),
    diff,if_neg (by rw [R.less]; exact not_lt.mpr u)]

include f in
theorem directed (facts : Facts M) (h : D.Whole R p a H x) (g : D.Whole R q b J y)
    (e : t < width R H) (v : t < width R J) (u : owner R a < parentAt R H t)
    (j : parentAt R J t = owner R b) :
    D.alphabet.lt (G.col y (R.S (offset R J t))) (G.col x (R.S (offset R H t))) := by
  rw [readParent f facts h e u.le,readParent f facts g v j.ge,j]
  have z (a) : program Frozen.pr_diff R (R.pair a a) = R.zero :=
    transfer facts R (P:=fun B z => program Frozen.pr_diff B (B.pair z z) = B.zero)
      (by track_pr) (by intro z; action_std; omega) a
  have lt : R.zero < field R (parentAt R H t) a := by
    have tr := transfer facts R (P:=fun B z => B.right z < B.left z →
        B.zero < program Frozen.pr_diff B (B.pair (B.left z) (B.right z))) (by track_pr) (by
      intro z
      action_std
      omega) (R.pair (parentAt R H t) (owner R a))
    simp only [R.left_pair,R.right_pair] at tr
    exact tr u
  have mem (k) : D.alphabet.has (embed G (embed G (embed G (G.numeral k)))) :=
    .inr ⟨_,.inr ⟨_,.inr ⟨_,⟨_,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  unfold field
  rw [z]
  exact .inr ⟨(mem _).resolve_left (by rintro ⟨_,_,e⟩; exact apart G _ _ e),
    (mem _).resolve_left (by rintro ⟨_,_,e⟩; exact apart G _ _ e),_,_,
    .inr ⟨⟨_,.inr ⟨_,⟨_,rfl⟩,rfl⟩,rfl⟩,⟨_,.inr ⟨_,⟨_,rfl⟩,rfl⟩,rfl⟩,_,_,
      .inr ⟨⟨_,⟨_,rfl⟩,rfl⟩,⟨_,⟨_,rfl⟩,rfl⟩,_,_,⟨_,_,rfl,rfl,by rw [R.less]; exact lt⟩,rfl,rfl⟩,
      rfl,rfl⟩,rfl,rfl⟩
end
end R5TRNeighbors
