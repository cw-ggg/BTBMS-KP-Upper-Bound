import R5TRRankPath
import R5UpperSeedsTrajectory

/-! Native snoc-tree readers. The dummy parent 0 cannot be a genuine one-based parent. -/
set_option autoImplicit false
namespace R5TRRank
open BTBMS (Forest Tree EntryAddr)
open TBMS.Native R5WCode R4Validity Encodable Denumerable
open Primrec (fst snd const)

abbrev Pos := ℕ × ℕ
abbrev Addr := List Pos × Pos

def dummy : Entry := (0,.nil)

def slot (x : Expr) (p : Pos) :=
  ((x.columns[p.1]?).bind fun c => c.entries[p.2]?).getD dummy

theorem slot_pr : Primrec₂ slot := by
  refine .mk (Primrec.option_getD.comp (Primrec.option_bind
    (Primrec.list_getElem?.comp (pr_columns.comp fst) (fst.comp snd)) ?_) (const dummy))
  exact .mk (Primrec.list_getElem?.comp (pr_entries.comp snd) (snd.comp (snd.comp fst)))

theorem slot_read (A : Forest) (p : Pos) : slot (enc A) p =
    (((A.cols[p.1]?).bind (·[p.2]?)).map cell).getD dummy := by
  rw [slot,columns,List.getElem?_map]
  cases h : A.cols[p.1]? with
  | none => rfl
  | some c => simp [entries]

theorem slot_lt (x : Expr) (p : Pos) (h : x ≠ .nil) : encode (slot x p).2 < encode x := by
  unfold slot
  have zero : encode dummy.2 < encode x := by cases x with
    | nil => contradiction
    | snoc a b => exact Nat.zero_lt_succ _
  cases hc : x.columns[p.1]? with
  | none => exact zero
  | some c =>
    simp only [Option.bind_some]
    cases he : c.entries[p.2]? with
    | none => exact zero
    | some e => exact (lt_entry _ _ (List.mem_of_getElem? he)).trans (lt_column _ _ (List.mem_of_getElem? hc))

noncomputable def grade (x : Expr) : ℕ :=
  if h : x = .nil then 0 else grade (slot x (0,0)).2 + 1
termination_by encode x
decreasing_by exact slot_lt _ _ h

theorem grade_pr : Primrec grade := by
  apply pr_chain grade encode (fun x => (slot x (0,0)).2)
    (fun x d => if x = .nil then 0 else d+1) Primrec.encode
    (snd.comp (slot_pr.comp Primrec.id (const (0,0))))
    (.mk (Primrec.ite (Primrec.eq.comp fst (const Expr.nil)) (const 0) (Primrec.succ.comp snd)))
  intro x d h
  rw [grade]; split_ifs with e
  · rfl
  · rw [h (slot_lt x _ e)]

theorem grade_enc (A : Forest) : grade (enc A) = g A := by
  rw [grade]; simp only [enc_nil,dite_eq_ite]
  obtain ⟨_|⟨_|⟨⟨p,H⟩,r⟩,cs⟩⟩ := A
  · rfl
  · simp [Tree.cols,slot_read,dummy,grade.eq_def (Expr.nil),g,BTBMS.Closure.profile,
      BTBMS.Closure.profileBody,BTBMS.Closure.profileAux,depth]
  · rw [first,if_neg (by simp [Tree.cols]),slot_read]
    exact congrArg Nat.succ (grade_enc H)
termination_by A

def address (a : Addr) : EntryAddr := ⟨⟨a.1,a.2.1⟩,a.2.2⟩

def locate (x : Expr) (a : Addr) := slot (a.1.foldl (fun t p => (slot t p).2) x) a.2

theorem locate_pr : Primrec₂ locate := by
  exact .mk (slot_pr.comp (Primrec.list_foldl (h := fun _ z => (slot z.1 z.2).2)
    (fst.comp snd) fst (.mk (snd.comp (slot_pr.comp (fst.comp snd) (snd.comp snd))))) (snd.comp snd))

theorem locate_nil (a : Addr) : locate .nil a = dummy := by
  obtain ⟨l,p⟩ := a
  induction l with
  | nil => rfl
  | cons i l ih => exact ih

theorem locate_read (A : Forest) (a : Addr) : locate (enc A) a =
    ((A.entryAt (address a)).map cell).getD dummy := by
  obtain ⟨l,p⟩ := a
  induction l generalizing A with
  | nil => exact slot_read A p
  | cons i l ih =>
    change locate (slot (enc A) i).2 (l,p) = _
    rw [slot_read]
    obtain ⟨j,k⟩ := i
    simp only [address,Tree.entryAt,Tree.colAt,Tree.forestAt]
    cases h : (A.cols[j]?).bind (·[k]?) with
    | none => exact locate_nil _
    | some y => exact ih y.2

end R5TRRank
