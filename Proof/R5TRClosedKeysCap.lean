import R5TRClosedKeysSupport
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace R5TRClosedKeys.Native
open BTBMS BTBMS.Scan BTBMS.Closure R5TRTrack R5TRClosed.Range
open R5TRNeighbors.Native (rootMap segment peel)
open R4Validity (enc)
variable {E H : Forest} {a : Addr} {l r t : ℕ}

/- Generalization of R5TRNeighbors.Native.formula to a sibling interval
   on a level with arbitrary path, including the outer path. -/
theorem riseAt (v : InL E) (first : (parents E (atLevel a l))[0]? = some (number a))
    (next : (parents E (atLevel a r))[0]? = some (number a)) :
    IsUpward E (atLevel a r) 0 ((atLevel a l).num 0) := by
  have mem := mem_colAddrs_of_parents next
  rw [parents_getElem?,Option.map_eq_some_iff] at next
  obtain ⟨⟨p,H⟩,g,h⟩ := next
  change p = _ at h
  subst p
  obtain ⟨col,b⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp mem)
  rw [Tree.entryAt,b,Option.bind_some] at g
  rw [IsUpward,b]; simp only [g]
  exact parent_lt_num v.1 first

theorem success (std : IsStd E) (slot : E.forestAt a.1 = some H) (len : l < (enc H).columns.length) (u : l < r)
    (first : (parents E (atLevel a l))[0]? = some (number a))
    (next : (parents E (atLevel a r))[0]? = some (number a))
    (inner : r ≤ endOf (enc H) l) :
    Success (litCap E (atLevel a r) 0 ((atLevel a l).num 0)) (localSuffix E (atLevel a r)) := by
  have v := std_inL std
  have mem := mem_colAddrs_of_parents next
  have rise := riseAt v first next
  apply cap_completion v (std_condP std) (cof_of_KS v (KS_std std)) _ _ _ rise
  · exact condV_litCap_D7 v.1 mem (Nat.zero_le _) (ColAddr.resolve_lt (R5TRClosed.Range.resolve a u))
  · apply condI_litCap_D7 v.2.1 mem (Nat.zero_le _)
    intro _ π ci ei h
    change a.1 = π ++ [(ci,ei)] at h
    simp only [h,ColAddr.num,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_singleton]
    omega
  apply condAK_litCap_D7 v rise
  rw [cutQuery_zero,cutStart,if_pos rfl]
  have eq : (atLevel a r).num 0 - 1 = (atLevel a (r-1)).num 0 := by
    simp only [ColAddr.num]; omega
  rw [eq]
  exact R5TRClosed.anyKeys (reaches (a:=(a.1,l)) v slot len (show l ≤ r-1 by omega)
    (show r-1 < r by omega) inner)

theorem formula (std : IsStd E) (hs : E.forestAt a.1 = some H) (u : l < r) (w : r < H.cols.length)
    (first : (parents E (atLevel a l))[0]? = some (number a))
    (next : (parents E (atLevel a r))[0]? = some (number a))
    (inner : r ≤ endOf (enc H) l) :
    (Tree.node (H.cols.drop r) : Forest) < BTBMS.Scan.shift ((atLevel a l).num 0) (r-l) (.node (H.cols.drop l)) := by
  have v := std_inL std
  have sc := stopData_litCap (riseAt v first next)
  simp only [List.take_zero] at sc
  obtain ⟨sd,rd,a,b,_,c⟩ := success std hs (by rw [R5TRClosed.width]; exact u.trans w) u first next inner
  rw [sc] at a
  cases a
  obtain ⟨f,layer,idx,_,_,_,cur,owner⟩ := rootData_spec sc b
  simp only [queryKeys,List.map_nil,cursor_nil_right] at cur
  have root : rd.col = atLevel a l := Option.some.inj (f.symm.trans (R5TRClosed.Range.resolve a u))
  rw [root] at layer idx owner
  have slot : E.forestAt a.1 = some H := hs
  have keep := forestAt_litCapAux_prefix 0 ((atLevel a l).num 0) r a.1 a.1 E
    List.prefix_rfl (Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp (mem_colAddrs_of_parents next)))
  rw [slot,List.drop_length,Option.map_some] at keep
  cases H with | node L =>
  change r < L.length at w
  simp only [litCapAux,List.take_zero,List.nil_append] at keep
  let T : List Column := L.take r ++ [[((atLevel a l).num 0,Tree.empty)]]
  have keep' := keep
  clear keep
  have keep : (litCap E (atLevel a r) 0 ((atLevel a l).num 0)).forestAt a.1 = some (.node T) := by
    rw [litCap,litCapBody,if_pos ((Tree.mem_colAddrs_iff _ _).mp (mem_colAddrs_of_parents next))]; exact keep'
  change (litCap E (atLevel a r) 0 ((atLevel a l).num 0)).forestAt a.1 = some (.node T) at keep
  have hlen : (L.take r).length = r := by simp [min_eq_left w.le]
  have own : rd.owner ≠ true := by
    intro h
    obtain ⟨F,g,t⟩ := owner.mp h
    rw [keep] at g
    cases g
    change l + 1 = T.length at t
    simp only [T,List.length_append,hlen,List.length_singleton] at t
    omega
  have per : (atLevel a r).num 0 - (atLevel a l).num 0 = r-l := by
    simp only [ColAddr.num]; omega
  have lh : l < (L.take r).length := hlen.symm ▸ u
  have eq : E.colAt (atLevel a l) = some ((L.take r)[l]) := by
    rw [List.getElem_take,Tree.colAt,slot]; exact List.getElem?_eq_getElem (u.trans w)
  have map := rootMap v eq (r-l)
  simp only [kernel,if_neg own,localSuffix,unconsumed,rootCol,rootForest,Tree.colAt,
    holeDepth,colDepth,period,layer,idx,cur,root,atLevel,slot,keep,Option.getD_some,
    Option.bind_some,List.drop_zero,Nat.sub_self,List.nil_append,per] at c
  have body : L.drop l = (L.take r)[l] :: ((L.take r).drop (l+1) ++ L.drop r) := by
    have h := congrArg (List.drop l) (List.take_append_drop r L).symm
    rwa [List.drop_append_of_le_length lh.le,List.drop_eq_getElem_cons lh,List.cons_append] at h
  simp only [Tree.cols,T,List.getElem?_append_left lh,List.getElem?_eq_getElem lh,
    Option.getD_some,List.drop_append_of_le_length (show l+1 ≤ (L.take r).length from lh),
    map] at c
  rw [replaceAt.eq_2 _ _ _ _ (by simp),List.dropLast_concat] at c
  rw [Tree.cols,body,BTBMS.Scan.shift,Tree.map,treeMapCols_eq_map,List.map_cons,List.map_append]
  simpa only [BTBMS.Scan.shift,Tree.map,treeMapCols_eq_map,Tree.cols] using c
theorem headAt (hs : E.forestAt a.1 = some H) {q : ℕ} {b : Column} (c : H.cols[t]? = some b)
    (p : (parents E (atLevel a t))[0]? = some q) : ∃ F rest, b = (q,F) :: rest := by
  simp only [parents,Tree.colAt,hs,Option.bind_some,c,Option.getD_some] at p
  cases b with
  | nil => cases p
  | cons a b => obtain ⟨j,F⟩ := a; cases p; exact ⟨_,_,rfl⟩



theorem block (std : IsStd E) (hs : E.forestAt a.1 = some H) (u : l < r) (w : r < H.cols.length)
    (first : (parents E (atLevel a l))[0]? = some (number a))
    (next : (parents E (atLevel a r))[0]? = some (number a))
    (inner : r ≤ endOf (enc H) l)
    (right : ∀ i, r < i → i < t → ∃ p, (parents E (atLevel a i))[0]? = some p ∧ number a < p) :
    segment H r t ≤ BTBMS.Scan.shift ((atLevel a l).num 0) (r-l) (segment H l r) := by
  have g := formula std hs u w first next inner
  have body : H.cols.drop l = (H.cols.take r).drop l ++ H.cols.drop r := by
    have h := congrArg (List.drop l) (List.take_append_drop r H.cols).symm
    rwa [List.drop_append_of_le_length (by simp; omega)] at h
  have b : H.cols.drop r = (H.cols.take t).drop r ++ (H.cols.drop r).drop (t-r) := by
    rw [List.drop_take,List.take_append_drop]
  rw [body,BTBMS.Scan.shift,Tree.map,treeMapCols_eq_map,List.map_append] at g
  conv at g => lhs; rw [b]
  conv at g => rhs; arg 1; rhs; rw [List.drop_eq_getElem_cons w,List.map_cons]
  rw [segment,segment,BTBMS.Scan.shift,Tree.map,treeMapCols_eq_map]
  refine peel (by simp; omega) ?_ g
  intro i c hi he
  rw [List.getElem?_drop] at he
  have lt : r+i < t := by have := (List.getElem?_eq_some_iff.mp he).choose; simp at this; omega
  rw [List.getElem?_take_of_lt lt] at he
  obtain ⟨p,h,above⟩ := right (r+i) (by omega) lt
  obtain ⟨F,rest,rfl⟩ := headAt hs he h
  obtain ⟨J,tail,eq⟩ := headAt hs (List.getElem?_eq_getElem w) next
  rw [eq,Tree.mapCol,Tree.cmpCol,shiftVal,if_neg (not_le.mpr (parent_lt_num (std_inL std).1 first)),
    Nat.compare_eq_gt.mpr above]
  rfl
end R5TRClosedKeys.Native
