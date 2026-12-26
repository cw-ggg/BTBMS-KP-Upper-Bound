import R5TRNeighborsTransfer
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TRNeighbors
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open R5TRSplit

def Break (a b : List ℕ) := ∃ p i j s t, a = p ++ i :: s ∧ b = p ++ j :: t ∧ i < j

theorem prepend {a b} (p : List ℕ) (w : Break a b) : Break (p ++ a) (p ++ b) := by
  obtain ⟨q,i,j,s,t,rfl,rfl,h⟩ := w
  exact ⟨p++q,i,j,s,t,by rw [List.append_assoc],by rw [List.append_assoc],h⟩

def EncLt (a b : List ℕ) := ∀ s t, Break (a ++ 0 :: s) (b ++ 0 :: t)

theorem listLt {α : Type} (c : α → α → Ordering) (eq : ∀ a b, c a b = .eq → a = b)
    (z : α → List ℕ) (pos : ∀ a, ∃ k u, z a = k :: u ∧ 0 < k) (a b : List α)
    (cmp : ∀ x ∈ a, ∀ y, c x y = .lt → ∀ s t, Break (z x ++ s) (z y ++ t))
    (l : lexRun (a.map c) b = .lt) : EncLt (a.flatMap z) (b.flatMap z) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => cases l
    | cons y b =>
      obtain ⟨k,u,g,p⟩ := pos y
      intro s t
      rw [List.flatMap_cons,g]
      exact ⟨[],0,k,s,_,rfl,rfl,p⟩
  | cons x a ih =>
    cases b with
    | nil => cases l
    | cons y b =>
      rw [List.map_cons,lexRun] at l
      intro s t
      rw [List.flatMap_cons,List.flatMap_cons,List.append_assoc,List.append_assoc]
      cases w : c x y with
      | gt => rw [w] at l; cases l
      | lt => exact cmp _ (by simp) _ w _ _
      | eq =>
        rw [w] at l
        obtain rfl := eq _ _ w
        exact prepend _ (ih _ (fun v h => cmp v (.tail _ h)) l _ _)

def CellLt (x : Entry) := ∀ y, entryCmp x y = .lt → ∀ s t,
  Break ((x.1+2) :: (tapes (encode x.2)).1 ++ 0 :: s) ((y.1+2) :: (tapes (encode y.2)).1 ++ 0 :: t)

def ColLt (c : Column) := ∀ d, columnCmp c d = .lt → EncLt (tapes (encode c)).2 (tapes (encode d)).2

theorem cells (c : Column) (h : ∀ x ∈ c.entries, CellLt x) : ColLt c := by
  intro d v
  rw [spooled,spooled]
  rw [columnCmp,column_comparators] at v
  refine listLt entryCmp ?_ _ (fun a => ⟨a.1+2,_,rfl,by omega⟩) _ _ ?_ v
  · rintro ⟨n,a⟩ ⟨m,b⟩ e
    simp only [entryCmp] at e
    cases w : compare n m with
    | lt => rw [w] at e; cases e
    | gt => rw [w] at e; cases e
    | eq => rw [w] at e; rw [compare_eq_iff_eq.mp w,(cmp_eq_iff ..).mp e]
  intro x u y e s t
  change Break (((x.1 + 2) :: ((tapes (encode x.2)).1 ++ [0])) ++ s) (((y.1 + 2) :: ((tapes (encode y.2)).1 ++ [0])) ++ t)
  simpa only [List.cons_append,List.append_assoc,List.nil_append] using h x u y e s t

theorem columns (a b : Expr) (h : ∀ c ∈ a.columns, ColLt c) (lt : ExprLt a b) :
    EncLt (tapes (encode a)).1 (tapes (encode b)).1 := by
  rw [flatten,flatten]
  rw [ExprLt,TBMS.Native.cmp,expr_comparators] at lt
  refine listLt columnCmp (fun a b => (columnCmp_eq_iff ..).mp) _
    (fun _ => ⟨1,_,rfl,by decide⟩) _ _ ?_ lt
  intro x u y e s t
  change Break ((1 :: ((tapes (encode x)).2 ++ [0])) ++ s) ((1 :: ((tapes (encode y)).2 ++ [0])) ++ t)
  simpa only [List.cons_append,List.append_assoc,List.nil_append] using
    prepend [1] (h x u y e s t)

mutual
  theorem forest (a : Expr) : ∀ c ∈ a.columns, ColLt c := by
    match a with
    | .nil => simp [Expr.columns]
    | .snoc p c =>
      simp only [Expr.columns,List.mem_append,List.mem_singleton]
      rintro d (e|rfl)
      · exact forest p _ e
      exact cells d (row d)
  theorem row (c : Column) : ∀ x ∈ c.entries, CellLt x := by
    match c with
    | .nil => simp [Column.entries]
    | .snoc p n a =>
      simp only [Column.entries,List.mem_append,List.mem_singleton]
      rintro x (e|rfl)
      · exact row p _ e
      rintro ⟨m,b⟩ h s t
      simp only [entryCmp] at h
      cases w : compare n m with
      | lt => exact ⟨[],n+2,m+2,_,_,rfl,rfl,Nat.add_lt_add_right (compare_lt_iff_lt.mp w) _⟩
      | gt => rw [w] at h; cases h
      | eq =>
        rw [w] at h
        obtain rfl := compare_eq_iff_eq.mp w
        exact prepend [n+2] (columns a b (forest a) h s t)
end
end
end R5TRNeighbors
