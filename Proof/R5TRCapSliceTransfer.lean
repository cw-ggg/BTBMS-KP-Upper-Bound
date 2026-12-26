import R5TRCapSlicePieces
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 4500
namespace R5TRCapSlice
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRPhysicalCover R5TRLastWord R5TRSplit R5TRReadback R5TRAlignment
open TBMS.Native (Expr Column)
noncomputable section

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def CheckCut (x a h r k c j t n y z : N) :=
  program pr_column R (R.pair x a) = R.S c →
  ¬program pr_slot R (R.pair x (R.pair a h)) = R.zero → ¬h < j →
  InHeight R (R.pair a h) r →
  ¬program pr_slot R (R.pair x (R.pair r (R.S k))) = R.zero →
  exec R R.zero (capped R x r (R.S k) a) n = R.S y →
    program pr_column R (R.pair y a) = R.S (R.left z) ∧
    Pieces R x y (cutRoot R c j (part R (levelAt R x a) (R.S (R.right a)) t))
      (cutRoot R (R.left z) j R.zero) (R.left (R.right z)) (R.right (R.right z))
end

theorem checkCutStd (x a h r k c j t n y : ℕ) : ∃ z, CheckCut U x a h r k c j t n y z := by
  unfold CheckCut InHeight exec capped Pieces Fits cutRoot part levelAt
  simp only [program_std,pair_std,prod_std,zero_std,succ_std,ofNat_nat,encode_nat,
    ofNat_encode,some_iff,none_iff,expr_zero,encode_injective.eq_iff]
  by_contra! bad
  obtain ⟨src,hit,le,inside,term,out,_⟩ := bad 0
  obtain ⟨⟨p,H⟩,atH⟩ := Option.ne_none_iff_exists'.mp hit
  obtain ⟨⟨u,B⟩,get⟩ := Option.ne_none_iff_exists'.mp term
  obtain ⟨Z,eq⟩ := runSurround (p:=number (ofNat Addr a)) 0 (Nat.zero_lt_succ k) get out
  obtain ⟨tail,path⟩ := List.prefix_iff_eq_take.mpr inside
  simp only [heightPath,List.append_assoc,List.singleton_append] at path
  change ofNat Expr y = surround Z (ofNat Addr r).1 (ofNat Expr x) at eq
  rw [←path] at eq
  simp only [slot,src,Option.bind_some] at atH
  obtain ⟨D,P,S,col,left,right⟩ := splitRoute (r:=(ofNat Addr a).1) (i:=(ofNat Addr a).2)
    Z tail t le src atH
  rw [←eq] at col right
  have addr : (ofNat Addr a).2 = U.right a := by rw [unpair (α:=Route) (β:=ℕ),ofNat_nat]
  rw [addr] at left
  let d := 2*(ofNat Addr a).1.length
  have fail := (bad (Nat.pair (encode D) (Nat.pair (encode (P,S)) d))).2.2.2.2.2.2
  have pre : U.left (encode (P,S)) = encode P := lPair _ _
  simp only [lPair,rPair,pre,ofNat_encode] at fail
  unfold tapeOf at left right
  rw [encode_ofNat] at left right
  exact fail col left.symm right.symm

variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}
variable {x a h r k c j n y p H q B : M.N}

theorem cutWitness (facts : Facts M) (t : M.N)
    (src : program pr_column R (R.pair x a) = R.S c) (atH : cell R x a h p H)
    (le : j ≤ h) (inside : InHeight R (R.pair a h) r) (term : cell R x r (R.S k) q B)
    (out : exec R R.zero (capped R x r (R.S k) a) n = R.S y) :
    ∃ D z m, program pr_column R (R.pair y a) = R.S D ∧
      Pieces R x y (cutRoot R c j (part R (levelAt R x a) (R.S (R.right a)) t))
        (cutRoot R D j R.zero) z m := by
  let test : Raw.Pred := fun A w =>
    let d := A.left (A.left (A.left w))
    let e := A.right (A.left (A.left w))
    let f := A.left (A.right (A.left w))
    let g := A.right (A.right (A.left w))
    CheckCut A (A.left (A.left d)) (A.right (A.left d)) (A.left (A.right d)) (A.right (A.right d))
      (A.left e) (A.right e) (A.left f) (A.right f) (A.left g) (A.right g) (A.right w)
  have law : Raw.PRPred test := by
    unfold test CheckCut InHeight exec capped Pieces Fits cutRoot part levelAt
    dsimp only
    track_pr
  obtain ⟨w,checked⟩ := transferEx facts R law (by
    intro w
    unfold test
    simp only [lPair,rPair]
    exact checkCutStd ..)
    (R.pair (R.pair (R.pair (R.pair x a) (R.pair h r)) (R.pair k c))
      (R.pair (R.pair j t) (R.pair n y)))
  simp only [test,R.left_pair,R.right_pair] at checked
  have ne (u : M.N) : R.S u ≠ R.zero := by
    rw [R.z,R.s]; exact ((R.M.zero _).trans_lt (R.M.lt_next _)).ne'
  unfold cell at atH term
  exact ⟨_,_,_,checked src (by rw [atH]; exact ne _) (not_lt.mpr le) inside
    (by rw [term]; exact ne _) out⟩

theorem terminalCut (facts : Facts M) (src : program pr_column R (R.pair x a) = R.S c)
    (atH : cell R x a h p H) (le : j ≤ h) (inside : InHeight R (R.pair a h) r)
    (term : cell R x r (R.S k) q B) (out : exec R R.zero (capped R x r (R.S k) a) n = R.S y) :
    ∃ z m, Pieces R x y (cutRoot R c j (trunk R x a))
      (phase R (capped R x r (R.S k) a) a j n) z m := by
  obtain ⟨D,z,m,col,w⟩ := cutWitness facts
    (untilAt R (levelAt R x a) (R.right a) (parentAt R (levelAt R x a) (R.right a)))
    src atH le inside term out
  have dec (u : M.N) : sub R (R.S u) (R.S R.zero) = u :=
    transfer facts R (P:=fun A i => sub A (A.S i) (A.S A.zero) = i)
      (by track_pr) (by intro i; unfold sub; action_std; omega) u
  refine ⟨z,m,?_⟩
  unfold R5TRPhysicalCover.phase
  dsimp only
  rw [out,dec,col,dec]
  exact w
end
end R5TRCapSlice
