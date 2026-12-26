import R5UpperKernelRead
import R5WCodeTree

/-! Write native expressions as triples. Attached heights are shifted by two
in the first coordinate, exactly as in `Scan.wordAt_add`. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5UpperKernel
open BTBMS.Scan TBMS.Native R4Validity R5WCode R5AdmissibleDomain.Words
open Primrec (fst snd const)

abbrev Row := ℕ × Tape

def rise (l : Tape) : Tape := l.map fun a => (a.1 + 2,a.2)

def later (r : Row) : Tape := (1,0,r.1) :: r.2

def column (l : List Row) : Tape :=
  if l = [] then [(0,0,0)] else
    let a := l.head?.getD default
    (0,1,a.1) :: (a.2 ++ l.tail.flatMap later)

theorem pr_rise : Primrec rise := Primrec.list_map Primrec.id
  (.mk ((Primrec.nat_add.comp (fst.comp snd) (const 2)).pair (snd.comp snd)))

theorem pr_column : Primrec column := by
  have hd : Primrec (fun l : List Row => l.head?.getD default) :=
    Primrec.option_getD.comp Primrec.list_head? (const default)
  have tail : Primrec (fun l : List Row => l.tail.flatMap later) :=
    Primrec.list_flatMap Primrec.list_tail (.mk (Primrec.list_cons.comp
      ((const 1).pair ((const 0).pair (fst.comp snd))) (snd.comp snd)))
  exact Primrec.ite (Primrec.eq.comp Primrec.id (const [])) (const [(0,0,0)])
    (Primrec.list_cons.comp ((const 0).pair ((const 1).pair (fst.comp hd)))
      (Primrec.list_append.comp (snd.comp hd) tail))

def emit (x : Expr) : Tape :=
  x.columns.attach.flatMap fun (c : {c // c ∈ x.columns}) =>
    column (c.val.entries.attach.map fun (e : {e // e ∈ c.val.entries}) =>
    have _small : ec e.val.2 < ec x := (lt_entry _ _ e.property).trans (lt_column _ _ c.property)
    (e.val.1 - 1,rise (emit e.val.2)))
termination_by ec x
decreasing_by assumption

def row (f : Expr → Tape) (e : Entry) : Row := (e.1-1,rise (f e.2))

theorem emit_eq (x : Expr) : emit x =
    x.columns.flatMap fun c => column (c.entries.map (row emit)) := by
  rw [emit]
  have a : x.columns.attach.map Subtype.val = x.columns := by simp
  conv_rhs => rw [← a,List.flatMap_map]
  apply List.flatMap_congr
  intro c _
  apply congrArg column
  exact List.attach_map_val (f := row emit)

def emitNext (z : Unit × Expr) (t : List Tape) : Tape :=
  z.2.columns.flatMap fun c => column (c.entries.map (row fun x => t.getD (Encodable.encode x) []))

theorem pr_emit : Primrec emit := by
  have aux : Primrec₂ (fun _ : Unit => emit) := by
    apply pr_table _ emitNext
    · apply Primrec₂.mk
      apply Primrec.list_flatMap (pr_columns.comp (snd.comp fst))
      apply Primrec₂.mk
      apply pr_column.comp
      apply Primrec.list_map (pr_entries.comp snd)
      exact .mk ((Primrec.nat_sub.comp (fst.comp snd) (const 1)).pair
        (pr_rise.comp ((Primrec.list_getD []).comp (snd.comp (fst.comp fst))
          (Primrec.encode.comp (snd.comp snd)))))
    intro _ x t h
    rw [emit_eq]
    apply List.flatMap_congr
    intro c hc
    apply congrArg column
    apply List.map_congr_left
    intro e he
    exact congrArg (fun a => (e.1 - 1,rise a))
      (h e.2 ((lt_entry _ _ he).trans (lt_column _ _ hc)))
  exact aux.comp (const ()) Primrec.id

theorem rise_word (x : BTBMS.Forest) : rise (letters (word x)) = letters (wordAt (0+1) x) := by
  rw [wordAt_add 0 1]
  unfold rise letters word
  rw [List.map_map,List.map_map]
  rfl

theorem later_eq (c : Col) (h : ∀ e ∈ c, emit (enc e.2) = letters (word e.2)) :
    ((c.map cell).map (row emit)).flatMap later = letters (wordLater 0 c) := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    obtain ⟨p,x⟩ := a
    have hx : emit (enc x) = letters (word x) := h (p,x) (by simp)
    rw [List.map_cons,List.map_cons,List.flatMap_cons,ih (fun e he => h e (by simp [he])),wordLater]
    simp only [later,row,cell,Nat.add_one_sub_one,hx,rise_word]
    simp only [letters,List.map_cons,List.map_append,List.cons_append]
    rfl

theorem column_eq (c : Col) (h : ∀ e ∈ c, emit (enc e.2) = letters (word e.2)) :
    column ((col c).entries.map (row emit)) = letters (wordCol 0 c) := by
  rw [entries]
  match c with
  | [] => rfl
  | (p,x) :: c =>
    have hx : emit (enc x) = letters (word x) := h (p,x) (by simp)
    simp only [column,List.map_cons,List.cons_ne_nil,if_false,List.head?_cons,Option.getD_some,
      List.tail_cons,later_eq c (fun e he => h e (by simp [he])),wordCol,row,cell,
      Nat.add_one_sub_one,hx,rise_word]
    simp only [letters,List.map_cons,List.map_append]
    rfl

theorem letters_cols (cs : List Col) : letters (wordCols 0 cs) =
    cs.flatMap (fun c => letters (wordCol 0 c)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [wordCols,List.flatMap_cons,← ih]; simp [letters]

theorem emit_enc (x : BTBMS.Forest) : emit (enc x) = letters (word x) := by
  match x with
  | .node cs =>
    rw [emit_eq,columns,BTBMS.Tree.cols,List.flatMap_map,word,wordAt,letters_cols]
    apply List.flatMap_congr
    intro c hc
    exact column_eq c (fun e _ => emit_enc e.2)
termination_by sizeOf x
decreasing_by
  rename_i he
  have a := List.sizeOf_lt_of_mem hc
  have b := List.sizeOf_lt_of_mem he
  cases e
  simp at b ⊢
  omega

def write (x : Expr) : W := (emit x).flatMap fun a => [a.1,a.2.1,a.2.2]

theorem pr_write : Primrec write := Primrec.list_flatMap pr_emit
  (.mk (Primrec.list_cons.comp (fst.comp snd) (Primrec.list_cons.comp (fst.comp (snd.comp snd))
    (Primrec.list_cons.comp (snd.comp (snd.comp snd)) (const [])))))

theorem write_enc (x : BTBMS.Forest) : write (enc x) = pack x := by
  rw [write,emit_enc,letters,List.flatMap_map]
  rfl

end R5UpperKernel
