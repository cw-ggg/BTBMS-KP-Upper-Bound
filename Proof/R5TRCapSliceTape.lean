import R5TRCapSliceRoute
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000
namespace R5TRCapSlice
open TBMS.Native R5WCode Encodable R5TRTrack R5TRSplit R5TRReadback R5TRLastWord R5TRPhysicalCover
noncomputable section
variable {X Y H Z : Expr} {i j p h t : ℕ} {C : Column} {r : Route}

theorem splitAtCell {α : Type} {l : List α} {a : α} (e : l[i]? = some a) :
    l = l.take i ++ a :: l.drop (i+1) := by
  obtain ⟨w,g⟩ := List.getElem?_eq_some_iff.mp e
  rw [←g,←List.drop_eq_getElem_cons w,List.take_append_drop]

def front (X : Expr) (i : ℕ) (C : Column) (j : ℕ) :=
  flat (X.columns.take i) ++ 1 :: spool (C.entries.take j)

theorem oldRow (j t : ℕ) (get : X.columns[i]? = some C) :
    ∃ S, tapeOf X = front X i C j ++ (tapeOf (spliceRoot C j (portion X (i+1) t))).tail ++ S := by
  refine ⟨flat ((X.columns.drop (i+1)).drop (t-(i+1))),?_⟩
  have split : X.columns.drop (i+1) = (portion X (i+1) t).columns ++
      (X.columns.drop (i+1)).drop (t-(i+1)) := by
    rw [portion,TBMSY.Band.list_columns,List.drop_take,List.take_append_drop]
  have body : spool C.entries = spool (C.entries.take j) ++ spool (C.entries.drop j) := by
    simp only [spool,←List.flatMap_append,List.take_append_drop]
  unfold tapeOf front
  rw [tape,List.tail_cons,flatten,flatten]
  conv_lhs => rw [splitAtCell get]
  simp only [flat,List.flatMap_append,List.flatMap_cons,spooled,body]
  conv_lhs => rw [split,List.flatMap_append]
  simp

def fresh (C : Column) (h p : ℕ) (Y : Expr) := (Column.ofEntries (C.entries.take h)).snoc p Y

theorem freshColumn (h p : ℕ) (Y : Expr) (get : X.columns[i]? = some C) :
    (closeAt X i h p Y).columns = X.columns.take i ++ [fresh C h p Y] := by
  simp only [closeAt,get,Option.getD_some,Expr.columns,TBMSY.Band.list_columns,fresh]

theorem atFresh (h p : ℕ) (Y : Expr) (get : X.columns[i]? = some C) :
    (closeAt X i h p Y).columns[i]? = some (fresh C h p Y) := by
  have len : (X.columns.take i).length = i := List.length_take_of_le (List.getElem?_eq_some_iff.mp get).1.le
  rw [freshColumn h p Y get,List.getElem?_append_right len.le,len,Nat.sub_self]; rfl

theorem newRow (Y : Expr) (get : X.columns[i]? = some C) (le : j ≤ h) (len : h < C.entries.length) (p : ℕ) :
    tapeOf (closeAt X i h p Y) = front X i C j ++ (tapeOf (spliceRoot (fresh C h p Y) j .nil)).tail := by
  have eq : (fresh C h p Y).entries.take j = C.entries.take j := by
    rw [fresh,Column.entries,entries,List.take_append_of_le_length (by simp;omega),
      List.take_take,min_eq_left le]
  have body : spool (fresh C h p Y).entries = spool (C.entries.take j) ++
      spool ((fresh C h p Y).entries.drop j) := by
    rw [←eq]; simp only [spool,←List.flatMap_append,List.take_append_drop]
  unfold tapeOf front
  rw [flatten,freshColumn h p Y get,tape,List.tail_cons,flatten]
  simp [flat,spooled,body,Expr.columns]

theorem wrap (Y : Expr) (get : X.columns[i]? = some C) (atH : C.entries[h]? = some (p,H)) :
    ∃ P S, tapeOf X = P ++ tapeOf H ++ S ∧ tapeOf (closeAt X i h p Y) = P ++ tapeOf Y ++ [0,0] := by
  refine ⟨front X i C h ++ [p+2],0 :: spool (C.entries.drop (h+1)) ++ 0 :: flat (X.columns.drop (i+1)),?_,?_⟩
  · unfold tapeOf front
    rw [flatten]
    conv_lhs => rw [splitAtCell get]
    simp only [flat,List.flatMap_append,List.flatMap_cons,spooled]
    conv_lhs => rw [splitAtCell atH]
    simp [spool]
  unfold tapeOf front
  rw [flatten,freshColumn h p Y get]
  simp [flat,spooled,fresh,Column.entries,entries,spool]

theorem lookupFresh (Y : Expr) (get : X.columns[i]? = some C) (atH : C.entries[h]? = some (p,H)) :
    lookup (closeAt X i h p Y) (i,h) = some (p,Y) := by
  have len := List.length_take_of_le (List.getElem?_eq_some_iff.mp atH).1.le
  simp only [lookup,atFresh h p Y get,Option.bind_some,fresh,Column.entries,entries]
  rw [List.getElem?_append_right len.le,len,Nat.sub_self]; rfl
end
end R5TRCapSlice
