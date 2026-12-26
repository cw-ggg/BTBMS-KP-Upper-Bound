import R5TRRestoreTape
import R5TRClosedKeysNative
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace R5TRMixed.Native
open BTBMS BTBMS.Scan R5TRTrack R5TRNest R5TRReadback R5TRSplit R5WCode Encodable
open R4Validity (enc)
open R5TRNeighbors.Native (Traced)
open R5TRRestore.Native (Barrier Floor readSpool)
open R5TRClosed.Range (atLevel endOf inBody trunk)
open R5TRLastWord (spliceRoot tape)
variable {E F : Forest} {D : ℕ → Addr} {L i : ℕ} {a : Addr}

theorem barrier (v : InL E) (slot : E.forestAt a.1 = some F)
    (u : a.2 < (enc F).columns.length) (l : a.2 < i) (r : i < endOf (enc F) a.2) :
    Barrier E (address a) (atLevel a i) := by
  have floor (j) (x : a.2 < j) (y : j ≤ i) : Floor E (address a) (atLevel a j) := by
    intro p h
    have hi := y.trans_lt r
    have le := (inBody v slot u x hi).1
    rw [←R5TRClosed.Range.parent slot (hi.trans_le (not_lt.mp (R5TRLastWord.fence _ _ _ j u).2.1)),
      h,Option.map_some,Option.getD_some] at le
    exact Nat.le_of_succ_le_succ le
  refine ⟨R5TRClosed.Range.resolve a l,floor i l le_rfl,?_⟩
  intro k o lt g
  have b := ColAddr.resolve_lt g
  let j := k - (atLevel a 0).num 0
  have e : a.2 < j ∧ j < i ∧ (atLevel a j).num 0 = k := by
    simp only [j,ColAddr.num,address] at lt b ⊢; omega
  rw [←e.2.2,R5TRClosed.Range.resolve a e.2.1] at g
  cases g; exact floor j e.1 e.2.1.le

theorem full (v : InL E) (z : R5TRNest.answer (enc E) (D 0) = none) (chain : ∀ i, i < L → Good E D i)
    {n : ℕ} {c : TBMS.Native.Column} {B : TBMS.Native.Expr}
    (col : column (enc E) (D L) = some c)
    (eq : B = trunk (enc E) (D L) ∨ B = spliceRoot c (skip c) (trunk (enc E) (D L)))
    (m : n+2 ∈ (tapes (encode B)).1) : ∃ p, n = p+1 ∧ Traced D L p := by
  rw [column_enc,Option.map_eq_some_iff] at col
  obtain ⟨C,h,rfl⟩ := col
  have body : n+2 ∈ (tapes (encode (trunk (enc E) (D L)))).1 → ∃ p, n = p+1 ∧ Traced D L p := by
    intro m
    rw [Tree.colAt] at h
    obtain ⟨F,slot,u⟩ := Option.bind_eq_some_iff.mp h
    change E.forestAt (D L).1 = some F at slot
    have le : (D L).2 < (enc F).columns.length := by
      rw [R5TRClosed.width]; exact (List.getElem?_eq_some_iff.mp u).choose
    rw [R5TRClosed.Range.trunk,R5TRClosed.Range.height,inside_enc,slot,Option.map_some,Option.getD_some,flatten,portion,
      TBMSY.Band.list_columns,R4Validity.columns,flat,List.mem_flatMap] at m
    obtain ⟨c,h,m⟩ := m
    obtain ⟨d,g⟩ := List.mem_iff_getElem?.mp h
    rw [List.getElem?_drop] at g
    have lim := (List.getElem?_eq_some_iff.mp g).choose
    rw [List.length_take] at lim
    rw [List.getElem?_take_of_lt (lt_min_iff.mp lim).1,List.getElem?_map] at g
    obtain ⟨C,u,rfl⟩ := Option.map_eq_some_iff.mp g
    have read : E.colAt (atLevel (D L) ((D L).2 + 1 + d)) = some C := by
      rw [Tree.colAt,slot]; exact u
    simp only [spooled,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at m
    exact readSpool v z chain (j:=0) read (.inr (barrier v slot le (by omega) (lt_min_iff.mp lim).1))
      ((m.resolve_right (by omega)).resolve_left (by omega))
  rcases eq with rfl|rfl
  · exact body m
  rw [tape] at m
  simp only [List.mem_append,List.mem_cons] at m
  rcases m with a|m|a|m
  · omega
  · exact readSpool v z chain h (.inl ⟨rfl,le_rfl⟩) m
  · omega
  exact body m
end R5TRMixed.Native
