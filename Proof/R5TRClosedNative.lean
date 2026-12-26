import R5TRClosedLower
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5TRClosed
open BTBMS BTBMS.Scan BTBMS.Closure
open R5TRSplit (source lead place starts marked increasing out inner hit portion)
open R5TRLastWord (boundary fence)
open R4Validity (enc col)
open TBMS.Native (Expr ExprLt)
variable {E F : Forest} {i l : ℕ}

abbrev loc (E : Forest) := place 0 (enc E)
abbrev size (E : Forest) := (starts 0 (enc E)).length
abbrev rawChunk (E : Forest) (i : ℕ) := chunk E (loc E i) (loc E (i+1))
abbrev block (E : Forest) (i : ℕ) := norm E (loc E i) (loc E (i+1))
abbrev rest (E : Forest) (i : ℕ) : Forest := Tree.node (E.cols.drop (loc E i))

theorem width (E : Forest) : (enc E).columns.length = E.cols.length := by rw [R4Validity.columns,List.length_map]

theorem headZero (h : l < E.cols.length) : lead (source (enc E) l) = 0 ↔ E.cols[l]? = some [] := by
  rw [source,R4Validity.columns,List.getElem?_map,List.getElem?_eq_getElem h,Option.map_some,Option.getD_some,
    lead,R4Validity.entries]
  cases E.cols[l] with
  | nil => simp
  | cons x xs => simp [R4Validity.cell]

theorem idle (h : i < size E) : E.cols[loc E i]? = some [] := by
  have v := marked h
  rw [width] at v
  exact (headZero v.1).mp v.2

theorem limit (E : Forest) (i) : loc E i ≤ E.cols.length := by
  by_cases h : i < size E
  · exact (List.getElem?_eq_some_iff.mp (idle h)).choose.le
  exact (out (not_lt.mp h)).le.trans_eq (width E)

theorem nonempty (E : Forest) (i) : Filled E (loc E i) (loc E (i+1)) := by
  intro j a b
  have h := b.trans_le (limit E _)
  have ne := mt (headZero h).mpr (inner a b)
  rw [parents,topCol,List.getElem?_eq_getElem h,Option.getD_some]
  rw [List.getElem?_eq_getElem h] at ne
  cases g : E.cols[j] with
  | nil => exact (ne (congrArg some g)).elim
  | cons => exact ⟨_,rfl⟩

theorem finish (h : ¬ i < size E) : rest E i = Tree.empty := by
  rw [rest,loc,out (not_lt.mp h),width,List.drop_length]; rfl

theorem beginAt (v : InL E) : loc E 0 = 0 := by
  by_cases h : 0 < E.cols.length
  · have e : E.cols[0]? = some [] := by
      rw [List.getElem?_eq_getElem h]
      cases g : E.cols[0] with
      | nil => rfl
      | cons x xs =>
        have k : (parents E (top 0))[0]? = some x.1 := by rw [parents,topCol,List.getElem?_eq_getElem h,g]; rfl
        have lt := parent_lt_num v.1 k
        rw [numTop] at lt; omega
    obtain ⟨k,w,b⟩ := List.mem_iff_getElem.mp (hit.mpr ⟨(width E).symm ▸ h,(headZero h).mpr e⟩)
    rw [←R5TRSplit.get w] at b
    cases k with
    | zero => exact b
    | succ k => exact (Nat.not_lt_zero _ ((increasing (Nat.lt_of_succ_lt w) (Nat.lt_succ_self _)).trans_eq b)).elim
  exact Nat.eq_zero_of_le_zero ((limit E _).trans (not_lt.mp h))

theorem side (E : Forest) (i) : edge (rest E i).cols := by
  by_cases h : i < size E
  · exact .inr ⟨_,splitAtEmpty (idle h) (increasing h (Nat.lt_succ_self _))⟩
  rw [finish h]; exact .inl rfl

theorem cutAt (h : i < size E) :
    boundary (enc E) (loc E i) (lead (source (enc E) (loc E i))) = loc E (i+1) := by
  rw [(marked h).2]
  have a := fence _ _ 0 (loc E (i+1)) (marked h).1
  apply le_antisymm
  · by_cases b : i+1 < size E
    · exact not_lt.mp fun c => (a.2.2.2 (increasing h (Nat.lt_succ_self _)) c).ne (marked b).2.symm
    rw [loc,out (not_lt.mp b)]
    exact not_lt.mp a.2.1
  exact not_lt.mp fun b => inner a.1 b (Nat.eq_zero_of_le_zero
    (not_lt.mp (a.2.2.1 (b.trans_le ((limit E _).trans_eq (width E).symm)))))

theorem blockRead (v : InL E) (h : i < size E) :
    lower (loc E i) (portion (enc E) (loc E i + 1) (loc E (i+1))) = enc (block E i) := by
  rw [←normalized v (idle h),portion,R4Validity.columns,chunk,R4Validity.enc_node,List.map_drop,List.map_take]

theorem shrink (v : InL E) (w : InL F) (same : loc E i = loc F i)
    (lt : rest E i < rest F i) : i < size F ∧
    (i < size E → block E i < block F i ∨ block E i = block F i ∧
      loc E (i+1) = loc F (i+1) ∧ rest E (i+1) < rest F (i+1)) := by
  have y : i < size F := by
    by_contra bad
    rw [finish bad] at lt
    change Tree.cmpCols compare (E.cols.drop (loc E i)) [] = .lt at lt
    cases q : E.cols.drop (loc E i) <;> rw [q] at lt <;> cases lt
  refine ⟨y,fun x => ?_⟩
  have a := increasing x (Nat.lt_succ_self _)
  have b := increasing y (Nat.lt_succ_self _)
  rw [rest,rest,splitAtEmpty (idle x) a,splitAtEmpty (idle y) b] at lt
  rcases trim (D:=E.cols.drop (loc E (i+1))) (filledClean (nonempty E i)) (side F (i+1)) lt with s|⟨eq,d⟩
  · left
    apply (shift_lt_shift 0 (loc E i)).mp
    rw [block,restoreBlock v (idle x),block]
    conv => rhs; rw [same,restoreBlock w (idle y)]
    exact s
  right
  have len := congrArg List.length eq
  simp only [chunk,nodeCols,List.length_drop,List.length_take,min_eq_left (limit E _),min_eq_left (limit F _)] at len
  refine ⟨?_,?_,d⟩
  · rw [block,block,norm,norm,chunk,chunk]
    rw [chunk,chunk,nodeCols,nodeCols] at eq
    rw [eq,same]
  simp only [loc,Nat.succ_eq_add_one] at same a b len ⊢
  omega

end R5TRClosed
