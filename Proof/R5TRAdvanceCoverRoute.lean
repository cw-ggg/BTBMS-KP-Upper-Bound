import R5TRAdvanceCoverScan
import R5TRAdvancePeel
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 3400
namespace R5TRAdvanceCover
open BTBMS BTBMS.Scan BTBMS.Closure R5TRTrack R5TRPhysicalCover
open R5TRAdvance.Native
open R4Validity (enc col)
open R5TRNest (res)
open Encodable Denumerable
open scoped R5WCode R5KProgram
open TBMSY.BTBMS.NER.Raw (retain fs)
noncomputable section
variable {E : Forest} {t a m : Addr} {n r j : ℕ}

local notation "Q" => cutQuery (actualKeys E (address t)) n
local notation "cur" => Scan.cursor (actualKeys E (address a)) Q

theorem actualRest (lt : number a ≤ number t) :
    retain (number a+1) (number t - number a) (row (enc E) a) ((row (enc E) t).take n) =
      (row (enc E) a).drop cur := by
  rw [cutQuery,cursor_nu,keys,keys,←List.map_take,cursor_map WithTop.coe_strictMono,
    ←cursor_eq_scanCount,rowEq,rowEq,←List.map_take,R4Validity.retain_eq lt,←List.map_drop]
  simp only [R4Validity.keys,List.map_take]

theorem pathOfWalk (start : resolve t (number m) = some m)
    (w : walk (enc E) (encode (t,n)) m r = some a) :
    Scan.Path E (actualKeys E) (address t) Q (number m) (number a) ∧
    (address t).resolve 0 (number a) = some (address a) := by
  induction r generalizing a with
  | zero => cases w; exact ⟨.refl,res.mp start⟩
  | succ r ih =>
    rw [walk,Function.iterate_succ_apply',←walk] at w
    obtain ⟨d,h,g⟩ := Option.bind_eq_some_iff.mp w
    obtain ⟨⟨q,H⟩,v,u⟩ := Option.bind_eq_some_iff.mp g
    have l := ColAddr.resolve_lt (res.mp u)
    have e := ColAddr.resolve_num (res.mp u)
    obtain ⟨prev,seen⟩ := ih h
    refine ⟨prev.tail ⟨_,seen,?_⟩,?_⟩
    swap
    · change (address t).resolve 0 ((address a).num 0) = _
      rw [e,←ColAddr.resolve_of_resolve_lt seen l]
      exact res.mp u
    have lt : number d ≤ number t := (ColAddr.resolve_lt seen).le
    rw [residual,ofNat_encode,respond,actualRest lt,List.head?_drop,rowEq,
      List.getElem?_map,Option.map_eq_some_iff] at v
    obtain ⟨⟨p,B⟩,get,eq⟩ := v
    have num : p+1 = q := congrArg Prod.fst eq
    subst q
    rw [resp,get,Option.map_some]
    exact congrArg some e.symm

variable {C : TBMS.Native.Column}

theorem readProbe (src : (row (enc E) t).take n = C.entries.take n) (lt : number a ≤ number t)
    (bound : cur < (row (enc E) a).length) :
    probe ((enc E,a),(C,n),number t) = cur+1 := by
  change (if retain (number a+1) (number t - number a) (row (enc E) a) (C.entries.take n) = []
    then 0 else (row (enc E) a).length - (retain (number a+1) (number t - number a)
      (row (enc E) a) (C.entries.take n)).length + 1) = cur+1
  rw [←src,actualRest lt,if_neg (mt List.drop_eq_nil_iff.mp bound.not_ge),List.length_drop]
  omega
end
end R5TRAdvanceCover
