import R5TRClosedListBase
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TRClosedList.Native
noncomputable section
open TBMS.Native R5TRClosed
open R5TRSplit (lead source portion place starts marked increasing out)
variable {H J : Expr} {d e i : ℕ}

abbrev pos (d : ℕ) (H : Expr) := place (d+1) H
abbrev num (d : ℕ) (H : Expr) := (starts (d+1) H).length
abbrev seg (d : ℕ) (H : Expr) (i : ℕ) := lower d (portion H (pos d H i) (pos d H (i+1)))
abbrev tail (d : ℕ) (H : Expr) (i : ℕ) := lower d (portion H (pos d H i) H.columns.length)
abbrev Less (xs ys : List Column) := lexRun (xs.map columnCmp) ys = .lt

theorem cols (d : ℕ) (H : Expr) : (lower d H).columns = H.columns.map (lowerCol d) := by
  cases H with
  | nil => rfl
  | snoc H C => rw [lowerSnoc,Expr.columns,Expr.columns,List.map_append,cols d H]; rfl

theorem eqCols {x y : Expr} (h : x.columns = y.columns) : x = y := by
  apply (cmp_eq_iff x y).mp
  have t := (cmp_eq_iff y y).mpr rfl
  rw [TBMS.Native.cmp,expr_comparators,h]
  rwa [TBMS.Native.cmp,expr_comparators] at t

theorem entries (d : ℕ) (c : Column) : (lowerCol d c).entries = c.entries.map (fun a => (a.1-d,lower d a.2)) := by
  cases c with
  | nil => rfl
  | snoc c p H => rw [lowerColSnoc,Column.entries,Column.entries,List.map_append,entries d c]; rfl

theorem leadCol (d : ℕ) (c : Column) : lead (lowerCol d c) = lead c - d := by
  rw [lead,lead,entries,List.head?_map]
  cases c.entries.head? <;> simp

theorem byLead {c b : Column} (h : 1 < lead c) (k : lead b = 1) : columnCmp c b = .gt := by
  rw [columnCmp,column_comparators]
  unfold lead at h k
  cases hc : c.entries with
  | nil => rw [hc] at h; contradiction
  | cons u t =>
    rw [hc] at h
    cases hv : b.entries with
    | nil => rw [hv] at k; contradiction
    | cons v r =>
      rw [hv] at k
      change v.1 = 1 at k
      rw [List.map_cons,lexRun,entryCmp,Nat.compare_eq_gt.mpr (show v.1 < u.1 from k.trans_lt h)]

def Edge (xs : List Column) := xs = [] ∨ ∃ b bs, xs = b::bs ∧ lead b = 1

theorem trim {A B C D : List Column} (h : ∀ a ∈ A, 1 < lead a) (e : Edge D)
    (l : Less (A ++ C) (B ++ D)) : Less A B ∨ A = B ∧ Less C D := by
  induction A generalizing B with
  | nil => cases B with
    | nil => exact .inr ⟨rfl,l⟩
    | cons => exact .inl rfl
  | cons a A ih =>
    cases B with
    | nil =>
      rcases e with rfl|⟨b,bs,rfl,k⟩
      · cases l
      simp only [Less,List.cons_append,List.nil_append,List.map_cons,lexRun,byLead (h a (by simp)) k] at l
      cases l
    | cons b B =>
      simp only [Less,List.cons_append,List.map_cons,lexRun] at l ⊢
      cases g : columnCmp a b with
      | lt => exact .inl rfl
      | gt => rw [g] at l; cases l
      | eq =>
        rw [g] at l
        rcases ih (fun _ w => h _ (.tail _ w)) l with w|⟨rfl,w⟩
        · exact .inl w
        exact .inr ⟨by rw [(columnCmp_eq_iff ..).mp g],w⟩

theorem bound (d : ℕ) (H : Expr) (i : ℕ) : pos d H i ≤ H.columns.length := by
  by_cases b : i < num d H
  · exact (marked b).1.le
  exact (out (not_lt.mp b)).le

theorem tailCols (d : ℕ) (H : Expr) (i : ℕ) : (tail d H i).columns =
    (H.columns.drop (pos d H i)).map (lowerCol d) := by
  rw [tail,cols,portion,TBMSY.Band.list_columns,List.take_length]

theorem first (f : 0 < H.columns.length → lead (source H 0) = d+1) :
    pos d H 0 = 0 ∧ tail d H 0 = lower d H := by
  have z : pos d H 0 = 0 := by
    by_cases b : 0 < H.columns.length
    · obtain ⟨k,w,q⟩ := List.mem_iff_getElem.mp (R5TRSplit.hit.mpr ⟨b,f b⟩)
      rw [←R5TRSplit.get w] at q
      cases k with
      | zero => exact q
      | succ k => exact (Nat.not_lt_zero _ ((increasing (Nat.lt_of_succ_lt w) (Nat.lt_succ_self _)).trans_eq q)).elim
    exact Nat.eq_zero_of_le_zero ((bound d H 0).trans (not_lt.mp b))
  exact ⟨z,eqCols (by rw [tailCols,z,List.drop_zero,cols])⟩

theorem side (d : ℕ) (H : Expr) (i : ℕ) : Edge (tail d H i).columns := by
  rw [tailCols]
  by_cases b : i < num d H
  · obtain ⟨g,h⟩ := marked b
    rw [List.drop_eq_getElem_cons g,List.map_cons]
    rw [source,List.getElem?_eq_getElem g,Option.getD_some] at h
    exact .inr ⟨_,_,rfl,by rw [leadCol,h,Nat.add_sub_cancel_left]⟩
  rw [pos,out (not_lt.mp b),List.drop_length,List.map_nil]
  exact .inl rfl

theorem splitAt (b : i < num d H) :
    (tail d H i).columns = (seg d H i).columns ++ (tail d H (i+1)).columns := by
  have l : pos d H i < pos d H (i+1) := increasing b (Nat.lt_succ_self _)
  have v := congrArg (List.drop (pos d H i)) (List.take_append_drop (pos d H (i+1)) H.columns).symm
  rw [List.drop_append_of_le_length (by rw [List.length_take,min_eq_left (bound ..)]; exact l.le)] at v
  rw [tailCols,tailCols,seg,cols,portion,TBMSY.Band.list_columns,←List.map_append,←v]

theorem inside (b : i < num d H) (f : ∀ j, j < H.columns.length → ¬lead (source H j) < d+1) :
    ∃ c A, (seg d H i).columns = c::A ∧ ∀ a ∈ A, 1 < lead a := by
  have l : pos d H i < pos d H (i+1) := increasing b (Nat.lt_succ_self _)
  have z : pos d H i < (H.columns.take (pos d H (i+1))).length := by
    rw [List.length_take,min_eq_left (bound ..)]; exact l
  rw [seg,cols,portion,TBMSY.Band.list_columns,List.drop_eq_getElem_cons z,List.map_cons]
  refine ⟨_,_,rfl,?_⟩
  intro a ha
  obtain ⟨c,w,rfl⟩ := List.mem_map.mp ha
  obtain ⟨k,u⟩ := List.mem_iff_getElem?.mp w
  rw [List.getElem?_drop] at u
  have m := (List.getElem?_eq_some_iff.mp u).choose
  rw [List.length_take] at m
  have p := (lt_min_iff.mp m).1
  have q := (lt_min_iff.mp m).2
  rw [List.getElem?_take_of_lt p] at u
  have ne := R5TRSplit.inner (i:=i) (r:=d+1) (H:=H) ((Nat.lt_succ_self _).trans_le (Nat.le_add_right _ _)) p
  have g := lt_of_le_of_ne (not_lt.mp (f _ q)) (Ne.symm ne)
  rw [source,u,Option.getD_some] at g
  rw [leadCol]; omega

theorem shrink (f : ∀ j, j < H.columns.length → ¬lead (source H j) < d+1)
    (same : pos d H i = pos e J i) (l : ExprLt (tail d H i) (tail e J i)) :
    i < num e J ∧ (i < num d H → ExprLt (seg d H i) (seg e J i) ∨
    seg d H i = seg e J i ∧ pos d H (i+1) = pos e J (i+1) ∧ ExprLt (tail d H (i+1)) (tail e J (i+1))) := by
  simp only [ExprLt,TBMS.Native.cmp,expr_comparators] at l ⊢
  have y : i < num e J := by
    by_contra g
    rw [tailCols e J i,pos,out (not_lt.mp g),List.drop_length,List.map_nil] at l
    cases h : (tail d H i).columns <;> rw [h] at l <;> cases l
  refine ⟨y,fun x => ?_⟩
  have z : ∃ b B, (seg e J i).columns = b::B := by
    have t : pos e J i < pos e J (i+1) := increasing y (Nat.lt_succ_self _)
    rw [seg,cols,portion,TBMSY.Band.list_columns,List.drop_eq_getElem_cons (by rw [List.length_take,min_eq_left (bound ..)]; exact t),List.map_cons]
    exact ⟨_,_,rfl⟩
  obtain ⟨a,A,ha,v⟩ := inside x f
  obtain ⟨b,B,hb⟩ := z
  rw [splitAt x,splitAt y,ha,hb,List.cons_append,List.cons_append,List.map_cons,lexRun] at l
  rw [ha,hb,List.map_cons,lexRun]
  cases g : columnCmp a b with
  | lt => exact .inl rfl
  | gt => rw [g] at l; cases l
  | eq =>
    rw [g] at l
    rcases trim v (side e J (i+1)) l with w|⟨eq,w⟩
    · exact .inl w
    have r : seg d H i = seg e J i := eqCols (ha.trans (by rw [eq,(columnCmp_eq_iff ..).mp g,hb]))
    have t := congrArg (fun H => H.columns.length) r
    simp only [seg,cols,portion,TBMSY.Band.list_columns,List.length_map,List.length_drop,List.length_take,
      min_eq_left (bound ..)] at t
    have p : pos d H i < pos d H (i+1) := increasing x (Nat.lt_succ_self _)
    have q : pos e J i < pos e J (i+1) := increasing y (Nat.lt_succ_self _)
    exact .inr ⟨r,by omega,w⟩
end
end R5TRClosedList.Native
