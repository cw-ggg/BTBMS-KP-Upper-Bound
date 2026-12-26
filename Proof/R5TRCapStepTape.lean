import R5TRPhysicalCoverBridge
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3200
namespace R5TRCapStep
open BTBMS BTBMS.Scan BTBMS.Closure R5TRTrack R5TRSplit R5TRPhysicalCover R5TRReadback R5TRLastWord
open R4Validity (enc col)
open Encodable Denumerable
open TBMS.Native (Expr)
noncomputable section
abbrev wordOf (X : Forest) := tapeOf (enc X)
abbrev rowOf (C : Column) := spool (C.map R4Validity.cell)
abbrev flatOf (L : List Column) := flat (L.map col)

theorem nodeTape (L : List Column) : wordOf (.node L) = flatOf L := by
  rw [wordOf,tapeOf,flatten,R4Validity.columns]; rfl

theorem rowTape (C : Column) (j : ℕ) (B : Expr) :
    tapeOf (spliceRoot (col C) j B) = 1 :: (rowOf (C.drop j) ++ 0 :: tapeOf B) := by
  rw [tapeOf,tape,R4Validity.entries,←List.map_drop]

theorem splitAtEntry {C : Column} {h p : ℕ} {H : Forest} (e : C[h]? = some (p,H)) :
    C = C.take h ++ (p,H) :: C.drop (h+1) := by
  obtain ⟨lt,g⟩ := List.getElem?_eq_some_iff.mp e
  rw [←g,←List.drop_eq_getElem_cons lt,List.take_append_drop]

theorem splitRow {C : Column} {h p j : ℕ} {H : Forest} (e : C[h]? = some (p,H)) (le : j ≤ h) :
    rowOf (C.drop j) = rowOf ((C.take h).drop j) ++ (p+3) :: (wordOf H ++ 0 :: rowOf (C.drop (h+1))) := by
  have b : j ≤ (C.take h).length := by
    have := (List.getElem?_eq_some_iff.mp e).choose
    rw [List.length_take]; omega
  conv_lhs => rw [splitAtEntry e,List.drop_append_of_le_length b]
  simp [rowOf,spool,R4Validity.cell,wordOf,tapeOf]

theorem lastRow (C : Column) (j p : ℕ) (H : Forest) (le : j ≤ C.length) :
    rowOf ((C ++ [(p,H)]).drop j) = rowOf (C.drop j) ++ (p+3) :: (wordOf H ++ [0]) := by
  rw [List.drop_append_of_le_length le]
  simp [rowOf,spool,R4Validity.cell,wordOf,tapeOf]

theorem flatSplit {L : List Column} {a : ℕ} {C : Column} (e : L[a]? = some C) :
    flatOf L = flatOf (L.take a) ++ 1 :: (rowOf C ++ 0 :: flatOf (L.drop (a+1))) := by
  obtain ⟨lt,g⟩ := List.getElem?_eq_some_iff.mp e
  have eq : L = L.take a ++ C :: L.drop (a+1) := by
    rw [←g,←List.drop_eq_getElem_cons lt,List.take_append_drop]
  conv_lhs => rw [eq]
  simp [flatOf,flat,spooled,R4Validity.entries,rowOf]
theorem flatLast (L : List Column) (C : Column) :
    flatOf (L ++ [C]) = flatOf L ++ 1 :: (rowOf C ++ [0]) := by
  simp [flatOf,flat,spooled,R4Validity.entries,rowOf]

abbrev fill (k p t : ℕ) (r : Route) (E X : Forest) :=
  replaceAt 0 0 X r.length (litCapAux k p r t E)

theorem fillCons (k p t a h : ℕ) (r : Route) (L : List Column) {C : Column} {q : ℕ} {H : Forest}
    (e : L[a]? = some C) (g : C[h]? = some (q,H)) (X : Forest) :
    fill k p t ((a,h)::r) (.node L) X =
      .node (L.take a ++ [C.take h ++ [(q,fill k p t r H X)]]) := by
  have d : L.getD a [] = C := by rw [List.getD_eq_getElem?_getD,e]; rfl
  unfold fill
  rw [litCapAux_cons k p a h t r L (by rw [d]; exact g : (L.getD a [])[h]? = some (q,H)),
    d,List.length_cons,ker_replaceAt_zero_succ,mapLast_eq]
  simp only [List.dropLast_concat,List.getLast?_concat,Option.map_some,Option.toList_some,
    List.map_id_fun,id_eq]
  rw [mapLast_eq]
  simp only [List.dropLast_concat,List.getLast?_concat,Option.map_some,Option.toList_some,
    List.map_id_fun,id_eq]

/-- Each descent contributes exactly two trailing closing tokens. -/
theorem along (k p t : ℕ) (r : Route) (E : Forest) {C : Column}
    (s : E.colAt ⟨r,t⟩ = some C) (l : ℕ) :
    let B := portion ((inside (enc E) r).getD .nil) (t+1) l
    ∃ u v : List ℕ, wordOf E = u ++ (1 :: rowOf (C.take k)) ++ (tapeOf (spliceRoot (col C) k B)).tail ++ v ∧
      ∀ X, wordOf (fill k p t r E X) = u ++ wordOf X ++ List.replicate (2*r.length) 0 := by
  induction r generalizing E with
  | nil =>
    obtain ⟨L⟩ := E
    rw [colAt_node_nil] at s
    dsimp only
    let B := portion (enc (.node L)) (t+1) l
    have eq : flatOf (L.drop (t+1)) = tapeOf B ++ flatOf ((L.drop (t+1)).drop (l-(t+1))) := by
      unfold B tapeOf
      rw [flatten,portion,TBMSY.Band.list_columns,R4Validity.columns,Tree.cols,List.drop_take,
        ←List.map_drop,←List.map_take]
      simp only [flatOf,flat,←List.flatMap_append,←List.map_append,List.take_append_drop]
    refine ⟨flatOf (L.take t), flatOf ((L.drop (t+1)).drop (l-(t+1))),?_,?_⟩
    · rw [nodeTape,flatSplit s,eq,rowTape,List.tail_cons]
      change _ = _ ++ (_ ++ 0 :: tapeOf B) ++ _
      have b : rowOf C = rowOf (C.take k) ++ rowOf (C.drop k) := by
        simp only [rowOf,spool,←List.flatMap_append,←List.map_append,List.take_append_drop]
      rw [b]; simp
    intro X
    simp only [fill,litCapAux,List.length_nil]
    rw [ker_replaceAt_zero_zero _ _ (by simp),List.dropLast_concat,nodeTape]
    simp [flatOf,flat,wordOf,tapeOf,flatten,R4Validity.columns]
  | cons a r ih =>
    obtain ⟨a,h⟩ := a
    obtain ⟨L⟩ := E
    rw [colAt_node_cons] at s
    obtain ⟨⟨q,H⟩,g,y⟩ := Option.bind_eq_some_iff.mp s
    obtain ⟨D,e,b⟩ := Option.bind_eq_some_iff.mp g
    obtain ⟨u,v,eq,next⟩ := ih H y
    dsimp only
    rw [inside_enc,forestAt_node_cons,e,Option.bind_some,b,Option.bind_some,←inside_enc]
    refine ⟨flatOf (L.take a) ++ 1 :: (rowOf (D.take h) ++ (q+3) :: u),
      v ++ 0 :: (rowOf (D.drop (h+1)) ++ 0 :: flatOf (L.drop (a+1))),?_,?_⟩
    · have w := splitRow b (Nat.zero_le _)
      rw [List.drop_zero,List.drop_zero] at w
      rw [nodeTape,flatSplit e,w,eq]; simp
    intro X
    rw [fillCons k p t a h r L e b,nodeTape,flatLast]
    have w := lastRow (D.take h) 0 q (fill k p t r H X) (Nat.zero_le _)
    rw [List.drop_zero,List.drop_zero] at w
    rw [w,List.length_cons,Nat.mul_succ,List.replicate_add,next]
    simp [List.replicate_succ]
end
end R5TRCapStep
