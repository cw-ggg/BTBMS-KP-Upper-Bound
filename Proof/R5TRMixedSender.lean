import R5TRMixedRaw
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 5000
namespace R5TRMixed.Sender
open BTBMS BTBMS.Scan BTBMS.Closure R5KRank R5TRTrack R5TRNest
open R5TRLastWord (spliceRoot)
open R5TRPropagate (zeros)
open R5TRClosedChild (trunk_eq tailBody)
open R4Validity (enc)
open R5TRPhysicalCover (walkPath)
open TBMS.Native (Expr)
noncomputable section
variable {E : Forest} {a t m : Addr} {c C : TBMS.Native.Column}

theorem cursor (g : column (enc E) a = some c) :
    Scan.cursor (actualKeys E (address a)) (query 1) = skip c := by
  rw [column_enc,Option.map_eq_some_iff] at g
  obtain ⟨l,h,rfl⟩ := g
  rw [actualKeys,h,Option.getD_some]
  refine (cursor_query _ _ _).trans ?_
  generalize R4Validity.col l = C
  unfold skip zeros
  cases C.entries with
  | nil => rfl
  | cons e tail =>
    simp only [List.foldr_cons,List.head?_cons,Option.map_some,Option.some.injEq]
    split <;> omega

theorem residual (v : InL E) (g : column (enc E) a = some c) (j : ℕ) :
    spliceRoot c j (R5TRClosed.Range.trunk (enc E) a) = enc (R5KRank.residual E (address a) j) := by
  rw [column_enc,Option.map_eq_some_iff] at g
  obtain ⟨l,h,rfl⟩ := g
  have mem := (Tree.mem_colAddrs_iff ..).mpr (Option.isSome_iff_exists.mpr ⟨_,h⟩)
  have p : (R5KRank.rows E (address a))[(address a).col]? = E.colAt (address a) := by
    rw [R5KRank.rows,List.getElem?_take_of_lt (row_stop v mem),Tree.colAt]
    cases E.forestAt (address a).path <;> simp [Tree.empty,Tree.cols]
  rw [spliceRoot,trunk_eq v mem,tailBody,R4Validity.columns,R5KRank.residual,rtF_G5,Tree.cols,Tree.cols,
    List.getD_eq_getElem?_getD,p,h,Option.getD_some,R4Validity.enc_node,R4Validity.entries,List.map_cons,List.map_drop]
  rw [←List.map_drop]; rfl

theorem physical (std : IsStd E) {q r : ℕ} {H : Expr}
    (src : column (enc E) t = some c) (dst : column (enc E) a = some C)
    (lt : 0 < zeros c.entries) (old : slot (enc E) (t,0) = some (number m + 1,.nil))
    (new : slot (enc E) (t,1) = some (q+1,H)) (low : q < number a)
    (start : resolve t (number m) = some m) (w : walk (enc E) 1 m r = some a) :
    TBMS.Native.cmp (spliceRoot c (skip c) (R5TRClosed.Range.trunk (enc E) t))
      (TBMSY.BTBMS.NER.Raw.raise (number a + 1) (number t - number a)
        (spliceRoot C (skip C) (R5TRClosed.Range.trunk (enc E) a))) = .lt := by
  have v := std_inL std
  rw [residual v src,residual v dst,R4Validity.raise_enc]
  apply (R4Validity.lt_iff _ _).mpr
  obtain ⟨path,fin⟩ := walkPath start w
  have cur := cursor dst
  rw [column_enc,Option.map_eq_some_iff] at src
  obtain ⟨l,s,rfl⟩ := src
  simp only [slot,column_enc,s,Option.map_some,Option.bind_some,R4Validity.entries,
    List.getElem?_map,Option.map_eq_some_iff] at old new
  obtain ⟨⟨u,J⟩,prev,h₁⟩ := old
  obtain ⟨⟨p,F⟩,get,h₂⟩ := new
  have hu : u = number m := Nat.succ.inj (congrArg Prod.fst h₁)
  have hv : p = q := Nat.succ.inj (congrArg Prod.fst h₂)
  subst u p
  have head : (parents E (address t))[0]? = some (number m) := by simp [parents,s,prev]
  let X : R4Forest.Exit := ⟨E,v,_,mem_colAddrs_of_parents head,0,_,head⟩
  have eq : X.query = query 1 := by
    change cutQuery (actualKeys E (address t)) 1 = query 1
    simp only [cutQuery,actualKeys,s,Option.getD_some]
    refine (congrArg nu (consumed (number t) 1 l lt)).trans ?_
    apply nu_of_noninc
    exact R5TRNest.query_noninc _
  have hit : X.reaches X.m (number a) := by rw [R4Forest.Exit.reaches,eq]; exact path
  have tgt : X.target = some q := by simp [R4Forest.Exit.target,X,parents,s,get]
  have key := cap_lt X std hit (fun b h => (Option.some.inj (h.symm.trans tgt)) ▸ low) fin
  have sk : skip (R4Validity.col l) = 1 := by
    generalize R4Validity.col l = k at lt ⊢
    unfold skip
    unfold zeros at lt
    cases he : k.entries with
    | nil => simp [he] at lt
    | cons e tail =>
      simp only [List.head?_cons,Option.map_some,Option.some.injEq]
      simp only [he,List.foldr_cons] at lt
      split at lt
      · rename_i h; rw [if_pos h]
      omega
  rw [sk]
  rw [blockKey,blockKey,eq,cur] at key
  have le : number a ≤ number t := (ColAddr.resolve_lt fin).le
  have same := kappa_eq_E3 (number a) (number t - number a) 1 (number a) (Or.inr le_rfl)
    (R5KRank.residual E (address a) (skip C))
  rw [kappa_fix _ _ _ _ le_rfl,Nat.one_mul,Nat.add_sub_of_le le] at same
  exact (relKey_lt_iff (number t) _ _).mp (key.trans_eq same)
end
end R5TRMixed.Sender
