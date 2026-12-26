import R5TRClosedKeysCap
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace R5TRClosedKeys.Native
open BTBMS BTBMS.Scan BTBMS.Closure R5TRTrack R5TRClosed.Range R5WCode Encodable
open R5TRNeighbors.Native (segment)
open R5TRSplit (starts place lead source portion flatten flat)
open R5TRReadback (tapes)
open R4Validity (enc)
open TBMS.Native (Expr ExprLt)
variable {E F : Forest} {a : Addr} {i n : ℕ}

abbrev left (a : Addr) (B : Expr) (i : ℕ) := place (number a+1) B i
abbrev pos (a : Addr) (B : Expr) (i : ℕ) := a.2+1+left a B i
abbrev cut (a : Addr) (B : Expr) (i : ℕ) := portion B (left a B i) (left a B (i+1))

structure Site (E F : Forest) (a : Addr) (B : Expr) (i : ℕ) : Prop where
  slot : E.forestAt a.1 = some F
  len : pos a B i < (enc F).columns.length
  head : lead (source (enc F) (pos a B i)) = number a+1
  hit : (parents E (atLevel a (pos a B i)))[0]? = some (number a)
  edge : endOf (enc F) (pos a B i) = pos a B (i+1)
  piece : cut a B i = enc (segment F (pos a B i) (pos a B (i+1)))

theorem site (v : InL E) (h : (column (enc E) a).isSome) : ∃ F, ∀ i,
    i < (starts (number a+1) (trunk (enc E) a)).length → Site E F a (trunk (enc E) a) i := by
  rw [column_enc,Option.isSome_map,Tree.colAt] at h
  obtain ⟨C,t⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨F,slot,u⟩ := Option.bind_eq_some_iff.mp t
  change E.forestAt a.1 = some F at slot
  have le : a.2 < (enc F).columns.length := by rw [R5TRClosed.width]; exact (List.getElem?_eq_some_iff.mp u).choose
  have z : height (enc E) a = enc F := by rw [height,inside_enc,slot]; rfl
  let H := enc F
  let B := portion H (a.2+1) (endOf H a.2)
  have eq : trunk (enc E) a = B := by rw [R5TRClosed.Range.trunk,z]
  have ln : B.columns.length = endOf H a.2 - (a.2+1) := bound le
  rw [eq]
  refine ⟨F,?_⟩
  intro i g
  let j := place (number a+1) B i
  let k := place (number a+1) B (i+1)
  have ck : endOf H (a.2+1+j) = a.2+1+k := cuts le (leadLow v slot le)
    (fun _ l m => (inBody v slot le l m).1) g
  have b : k ≤ B.columns.length := by
    by_cases w : i+1 < (starts (number a+1) B).length
    · exact (R5TRSplit.marked w).1.le
    exact (R5TRSplit.out (not_lt.mp w)).le
  have q : j < k := R5TRSplit.increasing g (Nat.lt_succ_self _)
  have high : a.2+1+k ≤ endOf H a.2 := by omega
  have l : a.2+1+j < endOf H a.2 := by omega
  have len : a.2+1+j < H.columns.length := l.trans_le (not_lt.mp (R5TRLastWord.fence _ _ _ 0 le).2.1)
  have head : lead (source H (a.2+1+j)) = number a+1 := by
    rw [←cols _ _ _ l]; exact (R5TRSplit.marked g).2
  refine ⟨slot,len,head,?_,ck,?_⟩
  · rw [←parent slot len] at head
    cases e : (parents E (atLevel a (pos a B i)))[0]? with
    | none => rw [e] at head; cases head
    | some p => rw [e] at head; exact congrArg some (Nat.succ.inj head)
  rw [←R5TRNeighbors.cutEnc]
  change portion (portion H _ _) j k = portion H (a.2+1+j) (a.2+1+k)
  rw [portion,portion,portion,TBMSY.Band.list_columns,List.take_drop,List.take_take,min_eq_left high,List.drop_drop]

theorem safe (v : InL E) (z : R5TRNest.answer (enc E) a = none) {B : Expr} (s : Site E F a B i)
    (h : n+2 ∈ (tapes (encode (cut a B i))).1) : n = number a+1 ∨ number a+1+left a B i < n := by
  rw [s.piece,flatten,R4Validity.columns,flat,List.mem_flatMap] at h
  obtain ⟨c,m,w⟩ := h
  obtain ⟨C,u,rfl⟩ := List.mem_map.mp m
  obtain ⟨j,t⟩ := List.mem_iff_getElem?.mp u
  change ((F.cols.take (pos a B (i+1))).drop (pos a B i))[j]? = some C at t
  rw [List.getElem?_drop] at t
  have hi := (List.getElem?_eq_some_iff.mp t).choose
  rw [List.length_take] at hi
  have l := (lt_min_iff.mp hi).1
  rw [List.getElem?_take_of_lt l] at t
  have low : a.2 < pos a B i := by unfold pos; omega
  have g := levelGuard v s.slot low (Nat.le_add_right _ _) (l.trans_eq s.edge.symm) s.len s.head
  have e : (atLevel a (pos a B i)).num 0 = number a+1+left a B i := by
    simp only [number,address,pos,ColAddr.num]; omega
  rw [←e]
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at w
  exact safeRow v z (ColAddr.resolve_lt (R5TRClosed.Range.resolve a low)) g
    (by rw [Tree.colAt,s.slot]; exact t) ((w.resolve_right (by omega)).resolve_left (by omega))

theorem weak (std : IsStd E) {B : Expr} (s : Site E F a B i) (t : Site E F a B (i+1)) :
    ¬ ExprLt (TBMSY.BTBMS.NER.Raw.raise (number a+1+left a B i+1) (left a B (i+1)-left a B i)
        (cut a B i)) (cut a B (i+1)) := by
  have len := t.len
  have u : pos a B i < pos a B (i+1) := by
    rw [←s.edge]; exact (R5TRLastWord.fence _ _ _ 0 s.len).1
  have le := block std s.slot u (by rw [←R5TRClosed.width]; exact len) s.hit t.hit s.edge.ge
    (t:=pos a B (i+1+1)) (by
      intro j l h
      rw [←t.edge] at h
      have b := R5TRLastWord.fence _ _ (lead (source (enc F) (pos a B (i+1)))) j len
      have r := b.2.2.2 l h
      rw [t.head,←parent s.slot (h.trans_le (not_lt.mp b.2.1))] at r
      cases e : (parents E (atLevel a j))[0]? with
      | none => rw [e] at r; cases r
      | some p => rw [e] at r; exact ⟨_,rfl,Nat.lt_of_succ_lt_succ r⟩)
  have e : (atLevel a (pos a B i)).num 0 = number a+1+left a B i := by
    simp only [number,address,pos,ColAddr.num]; omega
  rw [e,show pos a B (i+1)-pos a B i = left a B (i+1)-left a B i by unfold pos; omega] at le
  rw [s.piece,t.piece,R4Validity.raise_enc,R4Validity.lt_iff]
  exact not_lt.mpr le
end R5TRClosedKeys.Native
