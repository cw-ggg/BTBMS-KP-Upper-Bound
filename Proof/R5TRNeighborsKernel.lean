import R5TRNeighborsCap
set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace R5TRNeighbors.Native
open BTBMS BTBMS.Scan BTBMS.Closure
variable {E H : Forest} {e : EntryAddr} {l r : ℕ}

theorem rootMap (v : InL E) {c : ColAddr} {C : Column} (g : E.colAt c = some C) (d : ℕ) :
    C.map (fun x => (x.1,shift (c.num 0) d x.2)) = Tree.mapCol (shiftVal (c.num 0) d) C := by
  rw [treeMapCol_eq_map]
  apply List.map_congr_left
  intro x h
  obtain ⟨j,u⟩ := List.mem_iff_getElem?.mp h
  have p := parent_lt_num_of_condV v.1 (o:=c) (k:=j) (p:=x.1) (H:=x.2)
    (by rw [Tree.entryAt,g,Option.bind_some]; exact u)
  simp only [shiftVal,if_neg (not_le.mpr p),shift]

theorem formula (std : IsStd E) (hs : E.heightAt e = some H) (u : l < r) (w : r < H.cols.length)
    (first : (parents E (atCol e l))[0]? = some (e.col.num 0))
    (next : (parents E (atCol e r))[0]? = some (e.col.num 0))
    (inner : ∀ i, l < i → i < r → ∃ p, (parents E (atCol e i))[0]? = some p ∧ e.col.num 0 < p) :
    (Tree.node (H.cols.drop r) : Forest) < shift ((atCol e l).num 0) (r-l) (.node (H.cols.drop l)) := by
  have v := std_inL std
  have sc := stopData_litCap (riseAt v first next)
  simp only [List.take_zero] at sc
  obtain ⟨sd,rd,a,b,_,c⟩ := success std u first next inner
  rw [sc] at a
  cases a
  obtain ⟨f,layer,idx,_,_,_,cur,owner⟩ := rootData_spec sc b
  simp only [queryKeys,List.map_nil,cursor_nil_right] at cur
  have root : rd.col = atCol e l := Option.some.inj (f.symm.trans (resolves e u))
  rw [root] at layer idx owner
  have slot : E.forestAt e.heightPath = some H := by rw [Tree.forestAt_heightPath,hs]
  have keep := forestAt_litCapAux_prefix 0 ((atCol e l).num 0) r e.heightPath e.heightPath E
    List.prefix_rfl (Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp (mem_colAddrs_of_parents next)))
  rw [slot,List.drop_length,Option.map_some] at keep
  cases H with | node L =>
  change r < L.length at w
  simp only [litCapAux,List.take_zero,List.nil_append] at keep
  let T : List Column := L.take r ++ [[((atCol e l).num 0,Tree.empty)]]
  have keep' := keep
  clear keep
  have keep : (litCap E (atCol e r) 0 ((atCol e l).num 0)).forestAt e.heightPath = some (.node T) := by
    rw [litCap,litCapBody,if_pos ((Tree.mem_colAddrs_iff _ _).mp (mem_colAddrs_of_parents next))]; exact keep'
  change (litCap E (atCol e r) 0 ((atCol e l).num 0)).forestAt e.heightPath = some (.node T) at keep
  have hlen : (L.take r).length = r := by simp [min_eq_left w.le]
  have own : rd.owner ≠ true := by
    intro h
    obtain ⟨F,g,t⟩ := owner.mp h
    rw [keep] at g
    cases g
    change l + 1 = T.length at t
    simp only [T,List.length_append,hlen,List.length_singleton] at t
    omega
  have per : (atCol e r).num 0 - (atCol e l).num 0 = r-l := by
    simp only [atCol,num_heightPath]; omega
  have lh : l < (L.take r).length := hlen.symm ▸ u
  have eq : E.colAt (atCol e l) = some ((L.take r)[l]) := by
    rw [List.getElem_take,Tree.colAt,slot]; exact List.getElem?_eq_getElem (u.trans w)
  have map := rootMap v eq (r-l)
  simp only [kernel,if_neg own,localSuffix,unconsumed,rootCol,rootForest,Tree.colAt,
    holeDepth,colDepth,period,layer,idx,cur,root,atCol,slot,keep,Option.getD_some,
    Option.bind_some,List.drop_zero,Nat.sub_self,List.nil_append,per] at c
  have body : L.drop l = (L.take r)[l] :: ((L.take r).drop (l+1) ++ L.drop r) := by
    have h := congrArg (List.drop l) (List.take_append_drop r L).symm
    rwa [List.drop_append_of_le_length lh.le,List.drop_eq_getElem_cons lh,List.cons_append] at h
  simp only [Tree.cols,T,List.getElem?_append_left lh,List.getElem?_eq_getElem lh,
    Option.getD_some,List.drop_append_of_le_length (show l+1 ≤ (L.take r).length from lh),
    map] at c
  rw [replaceAt.eq_2 _ _ _ _ (by simp),List.dropLast_concat] at c
  rw [Tree.cols,body,shift,Tree.map,treeMapCols_eq_map,List.map_cons,List.map_append]
  simpa only [shift,Tree.map,treeMapCols_eq_map,Tree.cols] using c
end R5TRNeighbors.Native
