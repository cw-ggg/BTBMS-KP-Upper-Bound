import R5TRClosedKernel
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5TRClosed
noncomputable section
open TBMS.Native R5WCode Encodable Denumerable
def lower (d : ℕ) : Expr → Expr :=
  Expr.rec (motive_1 := fun _ => Expr) (motive_2 := fun _ => Column)
    .nil (fun _ _ e c => e.snoc c) .nil (fun _ p _ c h => c.snoc (p-d) h)

def lowerCol (d : ℕ) : Column → Column :=
  Column.rec (motive_1 := fun _ => Expr) (motive_2 := fun _ => Column)
    .nil (fun _ _ e c => e.snoc c) .nil (fun _ p _ c h => c.snoc (p-d) h)

theorem lowerSnoc (d : ℕ) (x : Expr) (c : Column) :
    lower d (x.snoc c) = (lower d x).snoc (lowerCol d c) := rfl

theorem lowerColSnoc (d p : ℕ) (c : Column) (x : Expr) :
    lowerCol d (c.snoc p x) = (lowerCol d c).snoc (p-d) (lower d x) := rfl

/- Synchronous snoc traversal, following R5WCode.pr_raisedPair. -/
def lowerPair (p : Nat) (i : Nat) : Expr × Column :=
  (lower p (ofNat Expr i), lowerCol p (ofNat Column i))

def lowerNext (p : (Nat) × Nat) (t : List (Expr × Column)) : Expr × Column :=
  if p.2 = 0 then (.nil,.nil) else
  let i := (p.2 - 1).unpair
  let j := i.2.unpair
  let a := t.getD i.1 default
  ((a.1.snoc (t.getD i.2 default).2), a.2.snoc (j.1 - p.1) (t.getD j.2 default).1)

theorem pr_lowerPair : Primrec₂ lowerPair := by
  apply pr_table _ lowerNext
  · have n := Primrec.snd.comp (Primrec.fst (α := (Nat) × Nat) (β := List (Expr × Column)))
    have i := Primrec.unpair.comp (Primrec.nat_sub.comp n (Primrec.const 1))
    have j := Primrec.unpair.comp (Primrec.snd.comp i)
    have a := (Primrec.list_getD (default : Expr × Column)).comp Primrec.snd (Primrec.fst.comp i)
    have b := (Primrec.list_getD (default : Expr × Column)).comp Primrec.snd (Primrec.snd.comp i)
    have c := (Primrec.list_getD (default : Expr × Column)).comp Primrec.snd (Primrec.snd.comp j)
    exact .mk (Primrec.ite (Primrec.eq.comp n (Primrec.const 0))
      (Primrec.const (Expr.nil,Column.nil))
      ((pr_snoc.comp (Primrec.fst.comp a) (Primrec.snd.comp b)).pair
        (pr_csnoc.comp (Primrec.snd.comp a) ((Primrec.nat_sub.comp (Primrec.fst.comp j)
          (Primrec.fst.comp Primrec.fst)).pair (Primrec.fst.comp c)))))
  intro p i t h
  have eu (i : Nat) : ofNat Expr i = (unpack i).1 := by
    rw [← ofNat_encode (unpack i).1]; exact congrArg (ofNat Expr) (pack_unpack i).1.symm
  have cu (i : Nat) : ofNat Column i = (unpack i).2 := by
    rw [← ofNat_encode (unpack i).2]; exact congrArg (ofNat Column) (pack_unpack i).2.symm
  cases i with
  | zero => simp [lowerNext,lowerPair,unpack,lower,lowerCol]
  | succ i =>
    change ∀ x : Nat, x < i+1 → t.getD x default = lowerPair p x at h
    simp only [lowerNext,Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,
      h _ (Nat.lt_succ_of_le (Nat.unpair_left_le i)),
      h _ (Nat.lt_succ_of_le (Nat.unpair_right_le i)),
      h _ (Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le i))),lowerPair,eu,cu]
    conv_rhs => rw [unpack]
    rfl

theorem pr_lower : Primrec₂ (fun p : Nat => lower p) := by
  apply Primrec₂.mk
  refine (Primrec.fst.comp (pr_lowerPair.comp Primrec.fst (Primrec.encode.comp Primrec.snd))).of_eq ?_
  intro z; simp only [lowerPair,ofNat_encode]

open BTBMS (Forest Tree ColAddr EntryAddr)
open BTBMS.Scan BTBMS.Closure
open R4Validity (enc col)

mutual
  theorem lowerRaise (l : ℕ) (x : Expr) :
      lower l (TBMSY.BTBMS.NER.Raw.raise 1 l x) = x := by
    match x with
    | .nil => rfl
    | .snoc y c => rw [TBMSY.BTBMS.NER.Raw.raise,lowerSnoc,lowerRaise l y,lowerRaiseCol l c]
  theorem lowerRaiseCol (l : ℕ) (c : Column) :
      lowerCol l (TBMSY.BTBMS.NER.Raw.raiseColumn 1 l c) = c := by
    match c with
    | .nil => rfl
    | .snoc y p h =>
      rw [TBMSY.BTBMS.NER.Raw.raiseColumn,lowerColSnoc,lowerRaiseCol l y,lowerRaise l h]
      cases p <;> simp [TBMSY.BTBMS.NER.bump]
end

theorem lowerShift (l : ℕ) (X : Forest) : lower l (enc (shift 0 l X)) = enc X := by
  rw [←R4Validity.raise_enc]
  exact lowerRaise l _

theorem stableList {α : Type} (s : List α) (f : α → α) (h : ∀ x ∈ s, f x = x) : s.map f = s :=
  (List.map_congr_left (g:=id) h).trans (List.map_id _)

variable {E : Forest} {l r : ℕ}

def restore (l p : ℕ) := BTBMS.shiftVal 0 l (p-l)

theorem restoredCol (v : InL E) (z : E.cols[l]? = some []) (c : ColAddr)
    (seen : c.resolve 0 l = some (top l)) (C : BTBMS.Column) (h : E.colAt c = some C) :
    Tree.mapCol (restore l) C = C := by
  rw [treeMapCol_eq_map]
  apply stableList
  rintro ⟨p,H⟩ m
  obtain ⟨j,a⟩ := List.mem_iff_getElem?.mp m
  have le := emptyBarrier v z seen (k:=j) (p:=p) (by rw [BTBMS.Scan.parents,h,Option.getD_some,List.getElem?_map,a]; rfl)
  have eq : restore l p = p := by simp [restore,BTBMS.shiftVal,Nat.sub_add_cancel le]
  suffices Tree.map (restore l) H = H by simp only [eq,this]
  let d : EntryAddr := ⟨c,j⟩
  have slot : E.heightAt d = some H := by rw [Tree.heightAt,Tree.entryAt,h,Option.bind_some,a]; rfl
  cases H with | node L =>
    rw [Tree.map,treeMapCols_eq_map]
    apply congrArg Tree.node
    apply stableList
    intro B g
    obtain ⟨i,b⟩ := List.mem_iff_getElem?.mp g
    let u : ColAddr := ⟨d.heightPath,i⟩
    have inner := EntryAddr.resolve_host (e:=d) (c:=u) (List.prefix_refl _)
    exact restoredCol v z u ((ColAddr.resolve_of_resolve_lt inner (ColAddr.resolve_lt seen)).symm.trans seen) B
      (by rw [Tree.colAt,Tree.forestAt_heightPath,slot]; exact b)
termination_by sizeOf C
decreasing_by
  have b₁ := List.sizeOf_lt_of_mem m
  have b₂ := List.sizeOf_lt_of_mem g
  simp at b₁; omega
def norm (E : Forest) (l r : ℕ) := Tree.map (fun k => k - l) (chunk E l r)

theorem restoreBlock (v : InL E) (z : E.cols[l]? = some []) (r : ℕ) :
    shift 0 l (norm E l r) = chunk E l r := by
  rw [shift,norm,treeMap_map,chunk,Tree.map,treeMapCols_eq_map]
  apply congrArg Tree.node
  apply stableList
  intro C b
  obtain ⟨i,a⟩ := List.mem_iff_getElem?.mp b
  rw [List.getElem?_drop] at a
  have be := (List.getElem?_eq_some_iff.mp a).choose
  rw [List.length_take] at be
  rw [List.getElem?_take_of_lt (by omega)] at a
  exact restoredCol v z _ (resolveTop (show l < l+1+i by omega)) _ a

theorem normalized (v : InL E) (z : E.cols[l]? = some []) (r : ℕ) :
    lower l (enc (chunk E l r)) = enc (norm E l r) := by
  exact (congrArg (fun X => lower l (enc X)) (restoreBlock v z r).symm).trans (lowerShift l _)

theorem weakNorm (std : BTBMS.IsStd E) (u : l < r) (z : E.cols[l]? = some [])
    (next : E.cols[r]? = some []) (fill : Filled E l r) {t : ℕ} (rt : r < t) (last : Filled E r t) :
    ¬ norm E l r < norm E r t := by
  have same : BTBMS.shiftVal l (r-l) ∘ BTBMS.shiftVal 0 l = BTBMS.shiftVal 0 r := by
    funext k; simp only [Function.comp,BTBMS.shiftVal]; split_ifs <;> omega
  intro h
  have g := (shift_lt_shift 0 r).mpr h
  rw [restoreBlock (std_inL std) next] at g
  have d := physical std u z next fill rt last
  rw [← restoreBlock (std_inL std) z,shift,shift,treeMap_map,same] at d
  exact g.not_ge d
end
end R5TRClosed
