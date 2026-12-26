import R5TRMixedSender
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 5000
namespace R5TRExtraPropagate.Native
open BTBMS BTBMS.Scan BTBMS.Closure R5KRank R5TRTrack R5TRNest
open R5TRLastWord (spliceRoot)
open R5TRPropagate (zeros)
open R5TRClosedChild (trunk_eq tailBody)
open R4Validity (enc)
open R5TRPhysicalCover (walkPath)
open TBMS.Native (Expr)
noncomputable section
variable {E : Forest} {t a m : Addr} {c C : TBMS.Native.Column} {k r q : ℕ} {H J : Expr}

/-- 一次消费任意长的裸前缀。允许发送者及源列同时耗尽。 -/
theorem physical (std : IsStd E) (src : column (enc E) t = some c) (dst : column (enc E) a = some C)
    (lt : k < zeros c.entries) (old : slot (enc E) (t,k) = some (number m+1,H))
    (low : slot (enc E) (t,k+1) = none ∨ slot (enc E) (t,k+1) = some (q+1,J) ∧ q < number a)
    (start : resolve t (number m) = some m) (w : walk (enc E) (k+1) m r = some a) :
    TBMS.Native.cmp (spliceRoot c (k+1) (R5TRClosed.Range.trunk (enc E) t))
      (TBMSY.BTBMS.NER.Raw.raise (number a+1) (number t - number a)
        (spliceRoot C (min (k+1) (zeros C.entries)) (R5TRClosed.Range.trunk (enc E) a))) = .lt := by
  have v := std_inL std
  obtain ⟨way,vis⟩ := walkPath start w
  have le : number a ≤ number t := (ColAddr.resolve_lt vis).le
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
  have eq : X.query = query (k+1) := by
    change cutQuery (actualKeys E (address t)) (k+1) = query (k+1)
    simp only [cutQuery,actualKeys,g,Option.getD_some]
    exact (congrArg nu (consumed (number t) (k+1) L lt)).trans (nu_of_noninc (R5TRNest.query_noninc _))
  have hit : X.reaches X.m (number a) := by rw [R4Forest.Exit.reaches,eq]; exact way
  have key := cap_lt X std hit down vis
  have cur : Scan.cursor (actualKeys E (address a)) (query (k+1)) = min (k+1) (zeros C.entries) := by
    obtain ⟨l,h,rfl⟩ := Option.map_eq_some_iff.mp ((column_enc E a).symm.trans dst)
    rw [actualKeys,h,Option.getD_some]
    exact cursor_query _ _ _
  rw [blockKey,blockKey,eq,cur] at key
  have same := kappa_eq_E3 (number a) (number t - number a) 1 (number a) (Or.inr le_rfl)
    (R5KRank.residual E (address a) (min (k+1) (zeros C.entries)))
  rw [kappa_fix _ _ _ _ le_rfl,Nat.one_mul,Nat.add_sub_of_le le] at same
  exact (relKey_lt_iff (number t) _ _).mp (key.trans_eq same)
end
end R5TRExtraPropagate.Native
