import R5TRPriceBlock
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5TRPrice
open R5TRTrack R5WCode Encodable Denumerable BTBMS.Scan
open TBMS.Native (Expr Column)
open R4Validity (enc)
noncomputable section
variable {x : Expr} {a b : Addr}

theorem positive {c : Column} (e : column x a = some c) : 0 < mass x a := by
  have h : 0 < weight x a (encode a) := by
    simp only [weight,ofNat_encode,if_pos (accurate.mpr (Relation.ReflTransGen.refl)),e,
      Option.map_some,Option.getD_some,Nat.zero_lt_succ]
  exact h.trans_le (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (covered e)))

theorem smaller {c : Column} (e : column x a = some c) (h : Above x b a)
    (l : number a < number b) : mass x b < mass x a := by
  have le (i : ℕ) : weight x b i ≤ weight x a i := by
    unfold weight
    dsimp only
    split
    · next hit => rw [if_pos (accurate.mpr ((accurate.mp hit).trans h))]
    exact Nat.zero_le _
  have lt : weight x b (encode a) < weight x a (encode a) := by
    have no : ¬Above x a b := fun u => l.not_ge (aboveLe u)
    simp only [weight,ofNat_encode,if_neg (mt accurate.mp no),
      if_pos (accurate.mpr (Relation.ReflTransGen.refl)),e,Option.map_some,
      Option.getD_some,Nat.zero_lt_succ]
  have mem := covered e
  unfold mass
  generalize addresses x = t at mem ⊢
  induction t with
  | nil => cases mem
  | cons i t ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with rfl|u
    · exact Nat.add_lt_add_of_lt_of_le lt (List.sum_le_sum (fun j _ => le j))
    exact Nat.add_lt_add_of_le_of_lt (le i) (ih u)

variable {E : BTBMS.Forest}

theorem first {q : ℕ} (p : (parents E (address b))[0]? = some q)
    (r : (address b).resolve 0 q = some (address a)) : father (enc E) b = some a := by
  rw [parents_getElem?,Option.map_eq_some_iff] at p
  obtain ⟨⟨_,_⟩,u,rfl⟩ := p
  rw [father,slot_enc,u]
  change resolve b (_ + 1 - 1) = _
  exact congrArg (Option.map tuple) r

theorem follow {k q : ℕ} (v : CondV E) (p : Path E (actualKeys E) (address b) [] k q)
    (r : (address b).resolve 0 k = some (address a)) :
    ∃ d : Addr, (address b).resolve 0 q = some (address d) ∧ Above (enc E) a d := by
  induction p with
  | refl => exact ⟨_,r,.refl⟩
  | @tail i j _ edge ih =>
    obtain ⟨d,u,w⟩ := ih
    have l := edge_lt v edge
    obtain ⟨o,e,g⟩ := edge
    rw [u] at e
    cases e
    rw [resp_eq_parents,cursor_nil_right] at g
    obtain ⟨o,t⟩ := Option.isSome_iff_exists.mp ((BTBMS.ColAddr.resolve_isSome_iff 0 (address b) j).mpr
      ⟨Nat.zero_le _,l.trans (BTBMS.ColAddr.resolve_lt u)⟩)
    exact ⟨tuple o,t,w.tail (first g ((BTBMS.ColAddr.resolve_of_resolve_lt u l).trans t))⟩

/-- Decreasing the actual query to the empty query embeds every slot
parent in the first-parent chain, on this very stack. -/
theorem along (v : InL E) {i q : ℕ} (s : (parents E (address b))[i]? = some q) :
    ∃ d : Addr, (address b).resolve 0 q = some (address d) ∧ Above (enc E) b d := by
  have c := mem_colAddrs_of_parents s
  induction i generalizing q with
  | zero =>
    have e := s
    rw [parents_getElem?,Option.map_eq_some_iff] at e
    obtain ⟨⟨j,H⟩,u,rfl⟩ := e
    obtain ⟨o,t⟩ := Option.isSome_iff_exists.mp ((BTBMS.ColAddr.resolve_isSome_iff 0 (address b) j).mpr
      ⟨Nat.zero_le _,parent_lt_num_of_condV v.1 u⟩)
    exact ⟨tuple o,t,.single (first s t)⟩
  | succ i ih =>
    have l := (List.getElem?_eq_some_iff.mp s).choose
    have u := List.getElem?_eq_getElem (Nat.lt_of_succ_lt l)
    obtain ⟨a,r,k⟩ := ih u
    have y := v.2.2.2.1 _ c _ _ s
    rw [if_neg (Nat.succ_ne_zero _),Nat.add_one_sub_one,u,Option.getD_some] at y
    obtain ⟨d,t,w⟩ := follow v.1 (path_replace v.1 (fun _ _ _ g =>
      path_nesting v.1 v.2.2.2.1 _ .nil (cutQuery_noninc _ _) (by exact le_of_not_gt (List.not_lt_nil _)) g) y) r
    exact ⟨_,t,k.trans w⟩

end
end R5TRPrice
