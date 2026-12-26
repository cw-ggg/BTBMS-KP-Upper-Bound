import R5TRRankPath
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5TRAbsentBody
open BTBMS BTBMS.Scan BTBMS.Closure R5TRRank
variable {E : Forest} {e d : EntryAddr} {H J : Forest} {p q : ℕ}

theorem key_lt (v : IsStd E) (he : E.entryAt e = some (p,H))
    (hd : E.entryAt d = some (q,J)) (lt : g H < g J) :
    relKey (e.col.num 0) H < relKey (d.col.num 0) J := by
  have h := std_inL v
  have pr : profile H < profile J := lt_of_not_ge fun z => lt.not_ge (mono z)
  by_cases nil : H = Tree.empty
  · subst H
    apply relKey_empty_lt
    exact lt_of_le_of_ne (empty_le_forest J) fun eq => lt.ne (congrArg g eq)
  obtain ⟨i,j,_,r⟩ := profile_of_entry h.2.1 he nil
  rw [r] at pr
  exact (relKey_lt_towKey h.1 h.2.1 h.2.2.1 he nil r).trans_le
    (towKey_le_relKey h.1 h.2.1 h.2.2.1 hd pr)

/-- 任给等级不低于容纳高度的实键，所有直接返回的整条边界都小于这个单字词。 -/
theorem below_singleton (v : IsStd E) (he : E.entryAt e = some (p,H))
    (hd : E.entryAt d = some (q,J)) (ge : g H ≤ g J) :
    ∀ c : ColAddr, e.Contains c → ∀ k, (parents E c)[k]? = some (e.col.num 0) →
      boundary (actualKeys E c) k < [((relKey (d.col.num 0) J : Key) : WithTop Key)] := by
  let m : WithTop Key := relKey (d.col.num 0) J
  have h := std_inL v
  suffices aux : ∀ n, ∀ c : ColAddr, c.num 0 = n → e.Contains c → ∀ k,
      (parents E c)[k]? = some (e.col.num 0) → boundary (actualKeys E c) k < [m] from
    fun c => aux _ c rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c hn contain k
    induction k using Nat.strong_induction_on with
    | _ k prev =>
      intro ret
      have hc := mem_colAddrs_of_parents ret
      have path := (condAK_iff _ _).mp h.2.2.2.1 c hc k _ ret
      have before : cutQuery (actualKeys E c) k < [m] := by
        rcases Relation.ReflTransGen.cases_tail path with eq|⟨z,_,edge⟩
        · cases k with
          | zero => exact List.nil_lt_cons _ _
          | succ k =>
            have b : k < (parents E c).length := by
              have := (List.getElem?_eq_some_iff.mp ret).1; omega
            simp only [cutStart,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,
              List.getElem?_eq_getElem b,Option.getD_some] at eq
            exact prev k (Nat.lt_succ_self _) ((List.getElem?_eq_getElem b).trans (congrArg some eq.symm))
        obtain ⟨o,resolve,resp⟩ := edge
        have inside := EntryAddr.contains_of_resolve contain resolve (edge_lt h.1 ⟨o,resolve,resp⟩)
        have lo : o.num 0 < n := by rw [ColAddr.resolve_num resolve,←hn]; exact ColAddr.resolve_lt resolve
        rw [Scan.resp_eq_parents] at resp
        have lt := ih _ lo o rfl inside _ resp
        have bound : cursor (actualKeys E o) (cutQuery (actualKeys E c) k) < (actualKeys E o).length := by
          rw [length_actualKeys]; simpa [parents] using (List.getElem?_eq_some_iff.mp resp).1
        exact ((cursor_spec _ _ (cutQuery_noninc _ _)).2 bound).trans lt
      rw [parents_getElem?,Option.map_eq_some_iff] at ret
      obtain ⟨⟨a,B⟩,cell,rfl'⟩ := ret
      dsimp only at rfl'
      subst a
      have r := std_return v he cell (isOwnerReturn_of_parent contain cell)
      obtain ⟨C,col,get⟩ := Tree.colAt_of_entryAt cell
      have len : k < (actualKeys E c).length := by
        rw [length_actualKeys,col,Option.getD_some]; exact (List.getElem?_eq_some_iff.mp get).1
      refine boundary_lt_of_cut (ksa:=[m]) (u:=0) len (by simp) before ?_
      have eq : (actualKeys E c)[k] = ((relKey (c.num 0) B : Key) : WithTop Key) := by
        obtain ⟨_,eq⟩ := List.getElem?_eq_some_iff.mp get
        simp [actualKeys,col,eq]
      rw [eq]
      exact WithTop.coe_lt_coe.mpr (key_lt v cell hd (r.trans_le ge))

/-- 严格返回等级扩展到同列至该返回为止的每一实槽。 -/
theorem prefix_grade (v : IsStd E) (he : E.entryAt e = some (p,H))
    {c : ColAddr} {i k : ℕ} (inside : e.Contains c)
    (ret : (parents E c)[k]? = some (e.col.num 0)) (le : i ≤ k)
    (hd : E.entryAt ⟨c,i⟩ = some (q,J)) : g J < g H := by
  by_contra! ge
  have lt := (cutQuery_mono (actualKeys E c) (Nat.succ_le_succ le)).trans_lt
    (below_singleton v he hd ge c inside k ret)
  obtain ⟨C,col,get⟩ := Tree.colAt_of_entryAt hd
  have len : i < (actualKeys E c).length := by
    rw [length_actualKeys,col,Option.getD_some]; exact (List.getElem?_eq_some_iff.mp get).1
  have eq : (actualKeys E c)[i] = ((relKey (c.num 0) J : Key) : WithTop Key) := by
    obtain ⟨_,eq⟩ := List.getElem?_eq_some_iff.mp get
    simp [actualKeys,col,eq]
  rw [cutQuery_succ len] at lt
  have ne := boundary_ne_nil len
  rw [boundary_eq_cutQuery,cutQuery_succ len] at ne
  obtain ⟨x,xs,hx⟩ := List.exists_cons_of_ne_nil ne
  have hi := le_of_mem_nuStep (cutQuery_noninc (actualKeys E c) i)
    (x:=(actualKeys E c)[i]) (y:=x) (by rw [hx]; exact List.mem_cons_self)
  rw [hx] at lt
  rw [eq] at hi
  rcases List.cons_lt_cons_iff.mp lt with z|⟨_,z⟩
  · exact z.not_ge hi
  exact (nil_le_list _).not_gt z
end R5TRAbsentBody
