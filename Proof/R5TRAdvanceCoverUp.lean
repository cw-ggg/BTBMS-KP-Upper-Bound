import R5TRAdvanceCoverBarrier
import R5TRAdvanceCoverBridge
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000
namespace R5TRAdvanceCover
open R5TRTrack R5TRPhysicalCover R5TRAdvance.Native
open R4Validity (enc)
open R5TRNest (res sees)
open Encodable Denumerable
open scoped R5WCode R5KProgram
noncomputable section
section
open BTBMS BTBMS.Scan BTBMS.Closure
open TBMS.Native (Expr)
open TBMSY.BTBMS.NER.Raw (fs)
variable {E : Forest} {t a m : Addr} {k r j h q : ℕ} {H J : Expr} {C : TBMS.Native.Column}
local notation "readAt" => fun A => probe ((A,a),(C,k+1),number t)
local notation "cap" => literal (enc E,t,k+1,number a)

theorem climb (v : IsStd E) (src : column (enc E) t = some C)
    (inc : heightPath (a,h) <+: t.1)
    (old : slot (enc E) (t,k) = some (number m+1,H))
    (low : slot (enc E) (t,k+1) = none ∨
      slot (enc E) (t,k+1) = some (q+1,J) ∧ q < number a)
    (start : resolve t (number m) = some m)
    (w : walk (enc E) (encode (t,k+1)) m r = some a) :
    (readAt) (enc E) ≠ 0 ∧ (readAt) cap = (readAt) (enc E) ∧
      ∃ i Y, fs cap i = some Y ∧ TBMS.Native.cmp (enc E) Y = .lt := by
  obtain ⟨way,vis⟩ := pathOfWalk start w
  obtain ⟨L,g,rfl⟩ := Option.map_eq_some_iff.mp ((column_enc E t).symm.trans src)
  simp only [slot,column_enc,g,Option.map_some,Option.bind_some,R4Validity.entries,
    List.getElem?_map] at old low
  obtain ⟨⟨p,B⟩,get,e⟩ := Option.map_eq_some_iff.mp old
  have pEq : p = number m := Nat.succ.inj (congrArg Prod.fst e)
  subst p
  have bound : k+1 ≤ L.length := (List.getElem?_eq_some_iff.mp get).choose
  have up : IsUpward E (address t) (k+1) (number a) := by
    rcases low with no|⟨hit,lt⟩
    · have empty := Option.map_eq_none_iff.mp no
      have le := List.getElem?_eq_none_iff.mp empty
      simp [IsUpward,g,le_antisymm bound le]
    obtain ⟨⟨p,F⟩,atH,eq⟩ := Option.map_eq_some_iff.mp hit
    have pEq : p = q := Nat.succ.inj (congrArg Prod.fst eq)
    simp [IsUpward,g,atH,pEq,lt]
  have head : cutStart E (address t) (k+1) = number m := by simp [cutStart,parents,g,get]
  obtain ⟨nz,same,i,Y,out,lt⟩ := stable v up (Nat.zero_lt_succ _) (by simpa [parents,g])
    (ColAddr.resolve_lt vis) src inc (by rwa [head])
  have capEq : cap = enc (litCap E (address t) (k+1) (number a)) := by
    rw [litCap_eq_aux g]; exact cap_enc _ _ _ _ E (by change (E.colAt (address t)).isSome; rw [g]; rfl)
  rw [capEq]
  exact ⟨nz,same,i,enc Y,out,(R4Validity.lt_iff _ _).mpr lt⟩
end

open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive R5WCode R5UpperSeeds R5TRAlignment
open R5UpperKernel (weak_test)
open TBMS.Native (Expr)
section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def original (x t n a c : N) := program pr_probe R
    (R.pair (R.pair x a) (R.pair (R.pair c n) (program pr_number R t)))

def Up (x t c k m H q J a h r w : N) :=
  program pr_column R (R.pair x t) = R.S c → InHeight R (R.pair a h) t →
  cell R x t k (R.S (program pr_number R m)) H →
  (program pr_slot R (R.pair x (R.pair t (R.S k))) = R.zero ∨
    cell R x t (R.S k) (R.S q) J ∧ q < program pr_number R a) →
  sees R t m → runs R x (R.pair t (R.S k)) m r = R.S a →
    ¬original R x t (R.S k) a c = R.zero ∧
    original R (capped R x t (R.S k) a) t (R.S k) a c = original R x t (R.S k) a c ∧
    Above R x t (R.S k) a (R.left w) (R.right w)
end

theorem upStd {E : BTBMS.Forest} (v : BTBMS.IsStd E) (t c k m H q J a h r : ℕ) :
    ∃ w, Up U (encode (enc E)) t c k m H q J a h r w := by
  unfold Up cell InHeight sees runs Above original capped exec
  simp only [program_std,pair_std,prod_std,zero_std,succ_std,ofNat_encode,ofNat_nat,encode_nat,
    some_iff,none_iff,num_std,encode_injective.eq_iff]
  by_contra! bad
  obtain ⟨src,inc,old,low,seen,way,_⟩ := bad 0
  have eq : encode (ofNat Addr t, k+1) = Nat.pair t k.succ := by
    change Nat.pair (encode (ofNat Addr t)) (k+1) = _; rw [encode_ofNat]
  obtain ⟨ne,same,i,Y,out,lt⟩ := climb v src (List.prefix_iff_eq_take.mpr inc) old low seen (by rwa [eq])
  have z := (bad (Nat.pair i (encode Y))).2.2.2.2.2.2
  rw [lPair,rPair,ofNat_encode] at z
  exact z ne same out lt

def checkUp : Raw.Pred := fun R z =>
  let u := R.left (R.left (R.left z))
  let v := R.right (R.left (R.left z))
  let w := R.right (R.left z)
  Up R (program state_pr R (R.left (R.left u))) (R.right (R.left u)) (R.left (R.right u)) (R.right (R.right u))
    (R.left (R.left v)) (R.right (R.left v)) (R.left (R.right v)) (R.right (R.right v))
    (R.left (R.left w)) (R.right (R.left w)) (R.right w) (R.right z)

variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}

theorem ascend (facts : Facts M) {x t c k m H q J a h r : M.N} (v : Valid R x)
    (col : program pr_column R (R.pair x t) = R.S c) (inc : InHeight R (R.pair a h) t)
    (old : cell R x t k (R.S (program pr_number R m)) H)
    (low : program pr_slot R (R.pair x (R.pair t (R.S k))) = R.zero ∨
      cell R x t (R.S k) (R.S q) J ∧ q < program pr_number R a)
    (seen : sees R t m) (way : runs R x (R.pair t (R.S k)) m r = R.S a) :
    original R x t (R.S k) a c ≠ R.zero ∧
    original R (capped R x t (R.S k) a) t (R.S k) a c = original R x t (R.S k) a c ∧
    ∃ i Y, Above R x t (R.S k) a i Y := by
  obtain ⟨b,u,rfl⟩ := v
  let g := Raw.PR.id.left.left.left.left.left
  have pr : Raw.PRPred checkUp := by
    unfold checkUp Up original InHeight cell sees runs Above capped exec
    dsimp only
    track_pr
  obtain ⟨z,test⟩ := transferEx facts R ((g.rel g weak_test.1).imp pr) (by
    intro y
    simp only [checkUp,lPair,rPair,weak_test.exact]
    let d := U.left (U.left y)
    let e := U.right (U.left y)
    let f := U.right y
    by_cases valid : weak (U.left (U.left d)) (U.left (U.left d))
    · obtain ⟨E,_,he,_,_⟩ := valid
      rw [program_std,ofNat_nat,encode_nat,readState he]
      obtain ⟨w,h⟩ := upStd ((R4Forest.Histories.represented _).mpr ⟨_,he⟩)
        (U.right (U.left d)) (U.left (U.right d)) (U.right (U.right d))
        (U.left (U.left e)) (U.right (U.left e)) (U.left (U.right e)) (U.right (U.right e))
        (U.left (U.left f)) (U.right (U.left f)) (U.right f)
      exact ⟨w,fun _ => h⟩
    exact ⟨0,fun h => (valid h).elim⟩)
    (R.pair (R.pair (R.pair (R.pair b t) (R.pair c k)) (R.pair (R.pair m H) (R.pair q J)))
      (R.pair (R.pair a h) r))
  simp only [checkUp,R.left_pair,R.right_pair] at test
  obtain ⟨ne,same,out⟩ := test u col inc old low seen way
  exact ⟨ne,same,_,_,out⟩
end
end R5TRAdvanceCover
