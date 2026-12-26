import R5TRPhysicalCoverCode
import R5TRNestMinimum
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5TRPhysicalCover
open BTBMS BTBMS.Scan BTBMS.Closure R5TRTrack R5TRNest
open R4Validity (enc)
open R5TRPropagate (zeros)
open TBMS.Native (Expr)
noncomputable section

/-- Only the last parent of the naked prefix and the first residual
parent are used here. The walk to the closing address is indispensable. -/
theorem actual {E : Forest} (h : IsStd E) {t m a : Addr} {k q r : ℕ}
    {c : TBMS.Native.Column} {H : Expr}
    (src : column (enc E) t = some c) (lt : k < zeros c.entries)
    (old : slot (enc E) (t,k) = some (number m + 1,.nil))
    (new : slot (enc E) (t,k+1) = some (q+1,H)) (low : q < number a)
    (start : resolve t (number m) = some m) (w : walk (enc E) (k+1) m r = some a) :
    let K := literal (enc E,t,k+1,number a)
    ∃ n Y, TBMSY.BTBMS.NER.Raw.fs K n = some Y ∧ TBMS.Native.cmp (enc E) Y = .lt := by
  obtain ⟨path,fin⟩ := walkPath start w
  rw [column_enc,Option.map_eq_some_iff] at src
  obtain ⟨l,s,rfl⟩ := src
  simp only [slot,column_enc,s,Option.map_some,Option.bind_some,R4Validity.entries,
    List.getElem?_map,Option.map_eq_some_iff] at old new
  obtain ⟨⟨u,J⟩,prev,h₁⟩ := old
  obtain ⟨⟨v,F⟩,get,h₂⟩ := new
  have hu : u = number m := Nat.succ.inj (congrArg Prod.fst h₁)
  have hv : v = q := Nat.succ.inj (congrArg Prod.fst h₂)
  subst u v
  have up : IsUpward E (address t) (k+1) (number a) := by simp [IsUpward,s,get,low]
  have bound : k+1 ≤ (parents E (address t)).length := by
    simp only [parents,s,Option.getD_some,List.length_map]
    exact (List.getElem?_eq_some_iff.mp get).choose.le
  have eq : cutQuery (actualKeys E (address t)) (k+1) = query (k+1) := by
    simp only [cutQuery,actualKeys,s,Option.getD_some]
    refine (congrArg nu (consumed (number t) (k+1) l lt)).trans ?_
    apply nu_of_noninc
    exact R5TRNest.query_noninc _
  have head : cutStart E (address t) (k+1) = number m := by simp [cutStart,parents,s,prev]
  obtain ⟨_,_,n,Y,_,gt,fs⟩ := physical h up (Nat.zero_lt_succ _) bound
    (ColAddr.resolve_lt fin) (by rwa [eq,head])
  have literalEq : literal (enc E,t,k+1,number a) = enc (litCap E (address t) (k+1) (number a)) := by
    rw [litCap_eq_aux s]
    exact cap_enc _ _ _ _ E (by change (E.colAt (address t)).isSome; rw [s]; rfl)
  exact ⟨n,enc Y,by rwa [literalEq],(R4Validity.lt_iff _ _).mpr gt⟩
end
end R5TRPhysicalCover
