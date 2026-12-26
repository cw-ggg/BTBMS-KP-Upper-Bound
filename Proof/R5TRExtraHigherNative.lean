import R5TRAdvanceCoverRoute
import R5TRMixedSender
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 5400
namespace R5TRExtraHigher
open BTBMS BTBMS.Scan BTBMS.Closure R5KRank R5TRTrack R5TRAdvance.Native
open R5TRLastWord (spliceRoot)
open R4Validity (enc)
open TBMS.Native (Expr)
open TBMSY.BTBMS.NER.Raw (retain)
open Encodable Denumerable
noncomputable section
variable {E : Forest} {t a m : Addr} {c C : TBMS.Native.Column} {k j r q : ℕ} {H J : Expr}

/-- 由实际扫描余段直接比较整块。即使扫描已耗尽，余段仍唯一确定余块。 -/
theorem physical (std : IsStd E) (src : column (enc E) t = some c) (dst : column (enc E) a = some C)
    (old : slot (enc E) (t,k) = some (number m+1,H))
    (low : slot (enc E) (t,k+1) = none ∨ slot (enc E) (t,k+1) = some (q+1,J) ∧ q < number a)
    (start : resolve t (number m) = some m) (w : walk (enc E) (encode (t,k+1)) m r = some a)
    (rest : retain (number a+1) (number t - number a) C.entries (c.entries.take (k+1)) = C.entries.drop j) :
    TBMS.Native.cmp (spliceRoot c (k+1) (R5TRClosed.Range.trunk (enc E) t))
      (TBMSY.BTBMS.NER.Raw.raise (number a+1) (number t - number a)
        (spliceRoot C j (R5TRClosed.Range.trunk (enc E) a))) = .lt := by
  have v := std_inL std
  obtain ⟨way,vis⟩ := R5TRAdvanceCover.pathOfWalk start w
  have le : number a ≤ number t := (ColAddr.resolve_lt vis).le
  have actual := R5TRAdvanceCover.actualRest (E:=E) (n:=k+1) le
  simp only [row,src,dst,Option.getD_some] at actual
  have cut := rest.symm.trans actual
  have splice : spliceRoot C j (R5TRClosed.Range.trunk (enc E) a) =
      spliceRoot C (Scan.cursor (actualKeys E (address a)) (cutQuery (actualKeys E (address t)) (k+1)))
        (R5TRClosed.Range.trunk (enc E) a) := by unfold spliceRoot; rw [cut]
  rw [splice]
  rw [R5TRMixed.Sender.residual v src,R5TRMixed.Sender.residual v dst,R4Validity.raise_enc]
  apply (R4Validity.lt_iff _ _).mpr
  obtain ⟨L,g,rfl⟩ := Option.map_eq_some_iff.mp ((column_enc E t).symm.trans src)
  simp only [slot,column_enc,g,Option.map_some,Option.bind_some,R4Validity.entries,
    List.getElem?_map] at old low
  obtain ⟨⟨p,B⟩,get,e⟩ := Option.map_eq_some_iff.mp old
  have pEq : p = number m := Nat.succ.inj (congrArg Prod.fst e)
  subst p
  have head : (parents E (address t))[k]? = some (number m) := by simp [parents,g,get]
  let X : R4Forest.Exit := ⟨E,v,_,mem_colAddrs_of_parents head,k,_,head⟩
  have down (b : ℕ) (hit : X.target = some b) : b < number a := by
    simp only [X,R4Forest.Exit.target,parents,g,Option.getD_some,List.getElem?_map] at hit
    obtain ⟨⟨p,B⟩,h,rfl⟩ := Option.map_eq_some_iff.mp hit
    simp only [h,Option.map_some,Option.some.injEq,reduceCtorEq,false_or] at low
    exact (Nat.succ.inj (congrArg Prod.fst low.1)).trans_lt low.2
  have key := cap_lt X std way down vis
  have same := kappa_eq_E3 (number a) (number t - number a) 1 (number a) (Or.inr le_rfl)
    (R5KRank.residual E (address a) (Scan.cursor (actualKeys E (address a)) X.query))
  rw [kappa_fix _ _ _ _ le_rfl,Nat.one_mul,Nat.add_sub_of_le le] at same
  exact (relKey_lt_iff (number t) _ _).mp (key.trans_eq same)
end
end R5TRExtraHigher
