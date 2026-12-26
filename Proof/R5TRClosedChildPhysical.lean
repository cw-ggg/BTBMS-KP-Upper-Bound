import R5TRClosedGood
import R5WBodiesClosed
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosedChild
open BTBMS BTBMS.Scan BTBMS.Closure R5KRank R5WBodies
open R5TRTrack R5TRClosed R5TRClosed.Range
open R5TRSplit (lead source portion)
open R4Validity (enc)
variable {E F : Forest} {a : Addr}

/-- The scanning fence is exactly the end of the first-parent subtree. -/
theorem boundary_eq (v : InL E) (slot : E.forestAt a.1 = some F)
    (u : a.2 < (enc F).columns.length) : endOf (enc F) a.2 = stop E (address a) := by
  let n := endOf (enc F) a.2
  have b := R5TRLastWord.fence (enc F) a.2 (lead (source (enc F) a.2)) n u
  have lo : a.2 < n := b.1
  have hi : n ≤ (enc F).columns.length := not_lt.mp b.2.1
  have mem (j : ℕ) (h : j < (enc F).columns.length) : atLevel a j ∈ E.colAddrs := by
    rw [R5TRClosed.width] at h
    rw [Tree.mem_colAddrs_iff,Tree.colAt,atLevel,slot,Option.bind_some,List.getElem?_eq_getElem h]; rfl
  change n = _
  apply le_antisymm
  · have w := Range.reaches v slot u (show a.2 ≤ n-1 by omega) (show n-1 < n by omega) le_rfl
    obtain ⟨o,g,t⟩ := under_path (d:=atLevel a (n-1)) v w
      ⟨_,Range.resolve a (show n-1 < n by omega),.refl⟩
    rw [show number a = (atLevel a a.2).num 0 from rfl,Range.resolve a lo] at g
    cases g
    have j := ((row_iff (a:=address a) (j:=n-1) v).mp
      (block_mem.mpr ⟨mem _ (by omega),t⟩)).2
    omega
  by_contra! bad
  have m := block_mem.mp ((row_iff (a:=address a) (j:=n) v).mpr ⟨lo.le,bad⟩)
  have l : n < (enc F).columns.length := by
    have g := (Tree.mem_colAddrs_iff ..).mp m.1
    simpa [address,Tree.colAt,slot,R5TRClosed.width] using g
  rcases Relation.ReflTransGen.cases_head m.2 with eq|⟨p,e,t⟩
  · exact lo.ne' (congrArg ColAddr.col eq)
  obtain ⟨q,r,w⟩ := Option.bind_eq_some_iff.mp e
  have k := Under.le t
  rw [ColAddr.resolve_num w] at k
  apply b.2.2.1 l
  apply lt_of_lt_of_le (leadLow v slot u)
  rw [←parent slot l]
  change (parents E (atLevel a n))[0]? = some q at r
  rw [r,Option.map_some,Option.getD_some]
  exact Nat.succ_le_succ k

/-- All physical slots of a non-root column, including its private heights,
are restored by re-adding the closed root number after subtraction. -/
theorem restore_col {r c : ColAddr} (v : InL E) (z : out E r = none)
    (mem : c ∈ blockCols E r) (ne : c ≠ r) (C : Column) (read : E.colAt c = some C) :
    Tree.mapCol (restore (r.num 0)) C = C := by
  rw [treeMapCol_eq_map]
  apply stableList
  rintro ⟨p,H⟩ m
  obtain ⟨j,g⟩ := List.mem_iff_getElem?.mp m
  have le := closed_support v mem (q:=p) (i:=j)
    (by rw [parents,read,Option.getD_some,List.getElem?_map,g]; rfl) z (fun e => (ne e).elim)
  have eq : restore (r.num 0) p = p := by simp [restore,BTBMS.shiftVal,Nat.sub_add_cancel le]
  suffices Tree.map (restore (r.num 0)) H = H by simp only [eq,this]
  let d : EntryAddr := ⟨c,j⟩
  have slot : E.heightAt d = some H := by rw [Tree.heightAt,Tree.entryAt,read,Option.bind_some,g]; rfl
  cases H with | node L =>
    rw [Tree.map,treeMapCols_eq_map]
    apply congrArg Tree.node
    apply stableList
    intro B w
    obtain ⟨i,u⟩ := List.mem_iff_getElem?.mp w
    let t : ColAddr := ⟨d.heightPath,i⟩
    have read' : E.colAt t = some B := by rw [Tree.colAt,Tree.forestAt_heightPath,slot]; exact u
    have mt := (Tree.mem_colAddrs_iff ..).mpr (Option.isSome_iff_exists.mpr ⟨_,read'⟩)
    have sub := Under.trans (block_mem.mp mem).2 (height_row v d mt)
    have diff : t ≠ r := by
      have lt := ColAddr.resolve_lt (EntryAddr.resolve_host (e:=d) (c:=t) (List.prefix_refl _))
      exact ((Under.le (block_mem.mp mem).2).trans_lt lt).ne' ∘ congrArg (ColAddr.num 0)
    exact restore_col v z (block_mem.mpr ⟨mt,sub⟩) diff B read'
termination_by sizeOf C
decreasing_by
  have b₁ := List.sizeOf_lt_of_mem m
  have b₂ := List.sizeOf_lt_of_mem w
  simp at b₁; omega

noncomputable section

def tailBody (E : Forest) (r : ColAddr) : Forest := .node ((R5KRank.rows E r).drop (r.col+1))
def clear (E : Forest) (r : ColAddr) : Forest := Tree.map (fun p => p - r.num 0) (tailBody E r)

theorem restored {r : ColAddr} (v : InL E) (z : out E r = none) :
    BTBMS.Scan.shift 0 (r.num 0) (clear E r) = tailBody E r := by
  rw [BTBMS.Scan.shift,clear,treeMap_map,tailBody,Tree.map,treeMapCols_eq_map]
  apply congrArg Tree.node
  apply stableList
  intro C h
  obtain ⟨i,g⟩ := List.mem_iff_getElem?.mp h
  rw [R5KRank.rows,List.getElem?_drop] at g
  have k := (List.getElem?_eq_some_iff.mp g).choose
  rw [List.length_take] at k
  rw [List.getElem?_take_of_lt (by omega)] at g
  have mem := (row_iff (a:=r) (j:=r.col+1+i) v).mpr ⟨by omega,by omega⟩
  refine restore_col v z mem (fun e => ?_) _ ?_
  · have u := congrArg ColAddr.col e
    change r.col+1+i = r.col at u
    omega
  rw [Tree.colAt]
  cases w : E.forestAt r.path with
  | none => simp [w,Tree.empty,Tree.cols] at g
  | some F => rw [w] at g; exact g

theorem trunk_eq (v : InL E) (mem : address a ∈ E.colAddrs) :
    Range.trunk (enc E) a = enc (tailBody E (address a)) := by
  obtain ⟨C,w⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff ..).mp mem)
  obtain ⟨F,slot,g⟩ := Option.bind_eq_some_iff.mp w
  change E.forestAt a.1 = some F at slot
  have u : a.2 < (enc F).columns.length := by rw [R5TRClosed.width]; exact (List.getElem?_eq_some_iff.mp g).choose
  rw [Range.trunk,Range.height,inside_enc,slot,Option.map_some,Option.getD_some,boundary_eq v slot u,
    portion,R4Validity.columns,tailBody,R4Validity.enc_node,R5KRank.rows,List.map_drop,List.map_take]
  simp only [address,slot,Option.getD_some]

def pad (F : Forest) : Forest := .node ([] :: F.cols)

theorem pad_lt (X Y : Forest) : pad X < pad Y ↔ X < Y := by cases X; cases Y; rfl

/-- The two key conventions differ only by a common initial empty column
and the fixed label embedding at zero. -/
theorem paid_eq {r : ColAddr} (v : InL E) (mem : r ∈ E.colAddrs) (z : out E r = none) :
    paid E r = relKey 0 (pad (clear E r)) := by
  have f := row_stop v mem
  have g : (R5KRank.rows E r)[r.col]? = E.colAt r := by
    rw [R5KRank.rows,List.getElem?_take_of_lt f,Tree.colAt]
    cases E.forestAt r.path <;> simp [Tree.empty,Tree.cols]
  have t := z
  rw [out,Scan.resp_eq_parents,parents,List.getElem?_eq_none_iff,List.length_map] at t
  have eq : paid E r = relKey (r.num 0) (pad (tailBody E r)) := by
    rw [paid,blockKey,residual,rtF_G5,Tree.cols,List.getD_eq_getElem?_getD,g,List.drop_eq_nil_of_le t]
    rfl
  rw [eq,←restored v z]
  generalize clear E r = H
  have s : pad (BTBMS.Scan.shift 0 (r.num 0) H) = BTBMS.Scan.shift 0 (r.num 0) (pad H) := by
    cases H; rfl
  rw [s,relKey,BTBMS.Scan.shift,treeMap_map,relKey]
  have e : relLabel (r.num 0) ∘ BTBMS.shiftVal 0 (r.num 0) = relLabel 0 := by
    funext p
    simp only [Function.comp,relLabel,BTBMS.shiftVal]
    split_ifs <;> simp only [Prod.mk.injEq,true_and] <;> omega
  exact congrArg (fun g => Tree.map g (pad H)) e

open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds

theorem key_eq (v : InL E) (mem : address a ∈ E.colAddrs) (z : out E (address a) = none) :
    R5TRClosed.key U (encode (enc E)) (encode a) = encode (enc (clear E (address a))) := by
  rw [R5TRClosed.key,trunkStd,trunk_eq v mem]
  action_std
  rw [←restored v z,number,lowerShift]

open R5TRAlignment R5TRRegistration

theorem before_iff {b : Addr} (v : InL E) (w : InL F)
    (ma : address a ∈ E.colAddrs) (mb : address b ∈ F.colAddrs)
    (za : out E (address a) = none) (zb : out F (address b) = none) :
    Before U (R5TRClosed.key U (encode (enc E)) (encode a))
      (R5TRClosed.key U (encode (enc F)) (encode b)) ↔ paid E (address a) < paid F (address b) := by
  rw [key_eq v ma za,key_eq w mb zb,beforeStd,paid_eq v ma za,paid_eq w mb zb,relKey_lt_iff,pad_lt]

theorem closed_out (h : R5TRNest.answer (enc E) a = none) : out E (address a) = none := by
  rw [R5TRNest.answer_eq,Option.map_eq_none_iff] at h
  exact h

theorem physical {b : Addr} {c : TBMS.Native.Column} (std : IsStd E)
    (za : R5TRNest.answer (enc E) a = none) (zb : R5TRNest.answer (enc E) b = none)
    (read : column (enc E) b = some c) (first : lead c = number a + 1)
    (res : R5TRTrack.resolve b (number a) = some a) :
    Before U (R5TRClosed.key U (encode (enc E)) (encode b))
      (R5TRClosed.key U (encode (enc E)) (encode a)) := by
  have r := R5TRNest.res.mp res
  rw [column_enc,Option.map_eq_some_iff] at read
  obtain ⟨C,h,rfl⟩ := read
  have mb := (Tree.mem_colAddrs_iff ..).mpr (Option.isSome_iff_exists.mpr ⟨_,h⟩)
  have ma := (Tree.mem_colAddrs_iff ..).mpr
    (onStack_colAt ((Tree.mem_colAddrs_iff ..).mp mb) ((ColAddr.resolve_spec ..).mp r).1)
  have step : up E (address b) = some (address a) := by
    rw [up,parents,h,Option.getD_some]
    cases C with
    | nil => simp [lead,R4Validity.entries] at first
    | cons e C =>
      simp only [lead,R4Validity.entries,List.map_cons,List.head?_cons,Option.getD_some,R4Validity.cell,
        Nat.succ.injEq] at first
      simpa only [List.map_cons,List.getElem?_cons_zero,Option.bind_some,first] using r
  have ca := closed_out za
  have cb := closed_out zb
  have src := std_inL std
  apply (before_iff src src mb ma cb ca).mpr
  exact (closed_descendant std ma ca cb (.single step)
    (fun e => (up_lt step).ne' (congrArg (ColAddr.num 0) e))).1

end
end R5TRClosedChild
