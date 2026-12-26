import R5TRCapSliceCut
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3500
namespace R5TRCapSlice
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRPhysicalCover R5TRLastWord R5TRSplit R5TRReadback
noncomputable section

theorem pr_pad : Primrec (fun n : ℕ => List.replicate n (0 : ℕ)) := by
  refine (Primrec.list_map (g:=fun _ _ => (0 : ℕ)) Primrec.list_range (.mk (Primrec.const 0))).of_eq ?_
  intro n; rw [List.map_const',List.length_range]

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def Pieces (E Y V T z m : N) :=
  Fits R V E z ∧ Fits R T Y (R.pair (R.left z) (program pr_pad R m))

def ReadPieces (E Y T z i : N) :=
  let l := program pr_size R z
  (i < l → raw R E i = raw R Y i) ∧ raw R Y (add R l i) = raw R T (R.S i)
end

variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}
variable {E Y V T z m : M.N}

theorem readPieces (facts : Facts M) (h : Pieces R E Y V T z m) (i : M.N) :
    ReadPieces R E Y T z i := by
  have law := transfer facts R (P:=fun B w =>
    let a := B.left (B.left w)
    let b := B.right (B.left w)
    let c := B.left (B.right w)
    let e := B.left a
    let y := B.right a
    let v := B.left b
    let t := B.right b
    let d := B.left c
    Pieces B e y v t d (B.right c) → ReadPieces B e y t d (B.right (B.right w)))
    (by dsimp only; unfold Pieces Fits ReadPieces; dsimp only; unfold raw add; track_pr) (by
      intro w
      dsimp only
      unfold Pieces Fits ReadPieces raw add
      simp only [program_std,pair_std,prod_std,succ_std,ofNat_nat,encode_nat,
        ofNat_encode,encode_injective.eq_iff]
      generalize U.left (U.left (U.right w)) = d
      generalize U.right (U.right w) = k
      rw [R5TRAlignment.unpair (α:=List ℕ) (β:=List ℕ) d]
      dsimp only
      rintro ⟨left,right⟩
      rw [←left,←right,List.append_assoc,List.append_assoc]
      constructor
      · intro lt; rw [List.getElem?_append_left lt,List.getElem?_append_left lt]
      rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
      generalize (tapes _).1 = L
      by_cases lt : k < L.tail.length
      · rw [List.getElem?_append_left lt,List.getElem?_tail]
      rw [List.getElem?_append_right (le_of_not_gt lt),List.getElem?_replicate,
        List.getElem?_eq_none (by rw [List.length_tail] at lt; omega)]
      split <;> rfl)
    (R.pair (R.pair (R.pair E Y) (R.pair V T)) (R.pair (R.pair z m) i))
  simp only [R.left_pair,R.right_pair] at law
  exact law h

theorem Pieces.slice (facts : Facts M) (h : Pieces R E Y V T z m) :
    R5TRPhysicalCover.Slice R E Y V T :=
  ⟨program pr_size R z,fun i => (readPieces facts h i).1,aligns facts h.1,
    fun i => (readPieces facts h i).2⟩
end
end R5TRCapSlice
