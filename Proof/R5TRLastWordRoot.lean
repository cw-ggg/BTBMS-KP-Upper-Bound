import R5TRLastWordAlign
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRLastWord
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback R5TRSplit
open Primrec (fst snd const)
noncomputable section
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window Table limit)
open R5TRBooks
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {G : Ground M} {X : Type} {Γ : Ctx M X}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {m : ℕ} {path : R5TRClock.Path m G}
  (f : Frame path R) (D : Frozen G)
variable {D} {u v p : M.R} {a H i k B j : M.N} (facts : Facts M)
variable {f} {W : Window G} {F : M.F} {x b y d : M.R}
local notation "A" => frozen W f facts
local notation "K" => Table.key (G:=G)
open R5TRPropagate (entry event last)
variable {n : M.N}

include facts in
theorem childLevel (R : RawModel M.pred) (h : cell R n a j k H) (l : M.N) :
    levelAt R n (child R a j l) = H := by
  have t := transfer facts R (P:=fun Z z =>
    let w := Z.left z
    let p := Z.left (Z.right z)
    let l := Z.right (Z.right z)
    program pr_slot Z w = Z.S p →
      levelAt Z (Z.left w) (Z.pair (program pr_heightPath Z (Z.right w)) l) = Z.right p)
    (by dsimp only; track_pr) (by
      intro z
      dsimp only [levelAt]
      action_std
      rw [some_iff,unpair (α:=Expr) (β:=Slot),unpair (α:=ℕ) (β:=Expr)]
      intro e
      simp only [heightPath,deep,e,Option.map_some,Option.getD_some,encode_ofNat])
    (R.pair (R.pair n (R.pair a j)) (R.pair (R.pair k H) l))
  simp only [R.left_pair,R.right_pair] at t
  exact t h

include facts in
theorem endAt (src : f.At n a j k H) (l : i < count R a H) :
    untilAt R H (root R a H i) (owner R a) = root R a H (R.S i) := by
  have r := (laws R facts _ _ _ (R.S i)).1 l
  have e (z) := fenceAt R facts _ _ (owner R a) z r.1
  have b := (bounds facts l).2
  let q := untilAt R H (root R a H i) (owner R a)
  rcases lt_trichotomy q (root R a H (R.S i)) with v|v|v
  · have h := (e q).2.2.1 (v.trans_le b)
    exact (h (interior facts src ⟨l,(e q).1.not_gt,v⟩ (e q).1)).elim
  · exact v
  have w := laws R facts (owner R a) H (R.S i) i
  by_cases t : R.S i < count R a H
  · have h := (e _).2.2.2 (r.2.2 (by rw [R.s]; exact R.M.lt_next _)) v
    exact (h.ne ((w.1 t).2.1.symm)).elim
  exact ((e i).2.1 ((w.2.1 t).symm.trans_lt v)).elim

include facts in
theorem original (src : f.At n a j k H) (l : i < count R a H) :
    trunk R (f.p.stateAt n) (addrAt R a j H i) =
      part R H (R.S (root R a H i)) (root R a H (R.S i)) := by
  unfold trunk addrAt
  rw [childLevel facts R src]
  have eq : R.right (child R a j (root R a H i)) = root R a H i := R.right_pair _ _
  rw [eq,show parentAt R H (root R a H i) = owner R a from ((laws R facts _ _ _ i).1 l).2.1,
    endAt facts src l]
end
end R5TRLastWord
