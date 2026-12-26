import R5TRCapSupportRows
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5TRCapSupport
open BTBMS BTBMS.Scan R5TRTrack R5TRNest R5TRNeighbors.Native
open R5TRSplit R5TRLastWord R5TRReadback Encodable R5WCode
open R4Validity (enc)
open TBMS.Native (Expr)
variable {E F : Forest} {D : ℕ → Addr} {L n : ℕ}

abbrev tailPart (X : Expr) (i : ℕ) :=
  portion X (i+1) (boundary X i (lead (source X i)))

theorem readTrunk (v : InL E) (z : R5TRNest.answer (enc E) (D 0) = none)
    (chain : ∀ i, i < L → Good E D i) {q : ℕ} {K : Forest} {l : Column}
    (level : E.forestAt (D L).1 = some F)
    (g : F.cols[(D L).2]? = some ((q,K)::l))
    (m : n+2 ∈ (tapes (encode (tailPart (enc F) (D L).2))).1) :
    ∃ p, n = p+1 ∧ Traced D L p := by
  let a := address (D L)
  have root : (parents E a)[0]? = some q := by
    simp [parents,Tree.colAt,a,address,level,g]
  have head : lead (source (enc F) (D L).2) = q+1 := by
    rw [source,R4Validity.columns,List.getElem?_map,g,Option.map_some,Option.getD_some,
      lead,R4Validity.entries]; rfl
  have bound : (D L).2 < (enc F).columns.length := by
    rw [R4Validity.columns,List.length_map]; exact (List.getElem?_eq_some_iff.mp g).choose
  let r := boundary (enc F) (D L).2 (q+1)
  have high (i) (lo : a.col < i) (hi : i < r) (C : Column) (p : ℕ) (H : Forest)
      (col : E.colAt (row a i) = some C) (get : C[0]? = some (p,H)) : q < p := by
    have b := (fence _ _ (q+1) i bound).2.2.2 lo hi
    change (E.forestAt (D L).1).bind (fun X => X.cols[i]?) = some C at col
    rw [level,Option.bind_some] at col
    rw [source,R4Validity.columns,List.getElem?_map,col,Option.map_some,Option.getD_some,
      lead,R4Validity.entries,List.head?_eq_getElem?,List.getElem?_map,get] at b
    exact Nat.lt_of_succ_lt_succ b
  rw [flatten,tailPart,head,portion,TBMSY.Band.list_columns,flat,List.mem_flatMap] at m
  obtain ⟨C,h,w⟩ := m
  obtain ⟨j,e⟩ := List.mem_iff_getElem?.mp h
  rw [List.getElem?_drop,List.getElem?_take] at e
  split at e
  · rename_i hi
    rw [R4Validity.columns,List.getElem?_map,Option.map_eq_some_iff] at e
    obtain ⟨B,t,rfl⟩ := e
    have ok := sameLevel v root high _ (show (D L).2 < (D L).2+1+j by omega) hi
    have col : E.colAt (row a ((D L).2+1+j)) = some B := by
      rw [Tree.colAt,show (row a ((D L).2+1+j)).path = (D L).1 from rfl,level]; exact t
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,spooled] at w
    exact readRow v z chain ok col ((w.resolve_right (by omega)).resolve_left (by omega))
  contradiction

abbrev actualBlock (x : Expr) (a : Addr) (c : TBMS.Native.Column) (j : ℕ) :=
  spliceRoot c j (tailPart ((inside x a.1).getD .nil) a.2)

def Origin (x : Expr) (D : ℕ → Addr) (L n : ℕ) : Prop :=
  (∃ i, i < L ∧ n = number (D i) + 1 ∧ resolve (D L) (number (D i)) = some (D i)) ∨
    ∃ j k H, ∃ t : ℕ, slot x (D L,j) = some (k,H) ∧ (tapes (encode H)).1[t]?.getD 0 = n+2

theorem readBlock (v : InL E) (z : R5TRNest.answer (enc E) (D 0) = none)
    (chain : ∀ i, i < L → Good E D i) (pos : 0 < L) {c : TBMS.Native.Column} {j : ℕ}
    (src : column (enc E) (D L) = some c) (skipLe : skip c ≤ j)
    (m : n+2 ∈ (tapes (encode (actualBlock (enc E) (D L) c j))).1)
    (old : n < number (D L)+1) : Origin (enc E) D L n := by
  rw [column_enc,Option.map_eq_some_iff] at src
  obtain ⟨l,col,rfl⟩ := src
  rw [actualBlock,tape] at m
  simp only [List.mem_cons,List.mem_append] at m
  rcases m with h|m|h|m
  · omega
  · rw [spool,List.mem_flatMap] at m
    obtain ⟨w,mem,t⟩ := m
    obtain ⟨i,g⟩ := List.mem_iff_getElem?.mp mem
    rw [List.getElem?_drop,R4Validity.entries,List.getElem?_map,Option.map_eq_some_iff] at g
    obtain ⟨⟨p,H⟩,get,rfl⟩ := g
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with (e|u)|e
    · obtain ⟨b,lt,rfl,hit⟩ := afterCut v z chain col (skipLe.trans (Nat.le_add_right _ i)) get
      exact .inl ⟨b,lt,Nat.add_right_cancel e,hit⟩
    · obtain ⟨r,read⟩ := List.mem_iff_getElem?.mp u
      refine .inr ⟨j+i,p+1,enc H,r,?_,?_⟩
      · rw [slot,column_enc,col,Option.map_some,Option.bind_some,R4Validity.entries,List.getElem?_map,get]; rfl
      rw [show (tapes (encode (enc H))).1[r]? = some (n+2) from read]; rfl
    omega
  · omega
  have live : l ≠ [] := by
    intro eq
    cases L with
    | zero => omega
    | succ b =>
      have hit := (chain b (Nat.lt_succ_self b)).1
      rw [R5TRNest.answer,column_enc,col,eq] at hit
      simp [cut_drop,R4Validity.entries] at hit
  obtain ⟨⟨q,K⟩,l',rfl⟩ := List.exists_cons_of_ne_nil live
  rw [Tree.colAt] at col
  obtain ⟨F,level,g⟩ := Option.bind_eq_some_iff.mp col
  rw [inside_enc,show E.forestAt (D L).1 = some F from level,Option.map_some,Option.getD_some] at m
  obtain ⟨p,rfl,t⟩ := readTrunk v z chain level g m
  obtain ⟨i,lt,rfl,h⟩ := t.resolve_left (by omega)
  exact .inl ⟨i,lt,rfl,h⟩
end R5TRCapSupport
