import R5TranslateLowNode
import R5TranslateRowsOrder
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5TranslateLow
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5UpperChecker R5UpperKB.Machine
open R5UpperTranslation R5TranslateVerified Encodable Denumerable
open Raw (PR PRPred Func)
open GapStudy GapStudy.ThreeSort
noncomputable section
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
local notation "M" => RawModel.standardModel
variable {a b c d f g : Func}

def change (s : Bool) (a : ℕ) (p : Formula) :=
  if s then put (((low p).renameN (up a)).rename (GapNext.Weak.Syntax.skip 3)) else put (low p)

def changeP (s : Bool) : Prog (fun z => formulaCode (change s (tag z) (read (val z)))) := by
  apply build
  cases s
  · exact pr_code.comp (pr_low.comp (pr_read.comp pr_val))
  exact pr_code.comp (pr_bodyAux.comp (pr_tag.pair (pr_read.comp pr_val)))

def upP : Prog (fun z => up (tag z) (val z)) := by
  apply build
  unfold up
  repeat' first | exact Primrec.id | prc

def topP : Prog topShift := by
  apply build
  unfold topShift
  repeat' first | exact Primrec.id | prc

def moved (s : Bool) (i p : α) := (changeP s).val R (R.pair i p)
def numberAt (s : Bool) (i x : α) := if s then upP.val R (R.pair i x) else x
def familyAt (s : Bool) (x : α) := if s then topP.val R x else x

theorem pr_moved (s : Bool) (h : PR a) (p : PR b) : PR (fun r z => moved r s (a r z) (b r z)) :=
  (changeP s).pr.comp (h.pair p)
theorem pr_numberAt (s : Bool) (h : PR a) (p : PR b) : PR (fun r z => numberAt r s (a r z) (b r z)) := by
  cases s
  · exact p
  exact upP.pr.comp (h.pair p)
theorem pr_familyAt (s : Bool) (p : PR a) : PR (fun r z => familyAt r s (a r z)) := by
  cases s
  · exact p
  exact topP.pr.comp p

def Moves (s : Bool) (i x : α) :=
  (x < i → numberAt R s i x = x) ∧
  (¬x < i → numberAt R s i x = if s then R.S (R.S x) else x)

def Origin (s : Bool) (i p : α) :=
  let t := R.left p
  let u := R.right p
  let x := R.left u
  let q := R.right u
  let y := R.left q
  let z := R.right q
  let m := moved R s i
  let v := numberAt R s i
  let F := familyAt R s z
  (t = num R 0 → Moves R s i x ∧ Moves R s i q ∧ m p = Eqn R (v x) (v q)) ∧
  (t = num R 1 →
    (x = R.zero → (z = R.zero → F = R.zero) ∧
      (z ≠ R.zero → F = if s then R.S (R.S (R.S z)) else z) ∧ m p = Rel R R.zero y F) ∧
    (x ≠ R.zero → Moves R s i y ∧ Moves R s i z ∧ m p = Rel R x (v y) (v z))) ∧
  (t = num R 2 → Moves R s i x ∧ m p = R.pair (num R 2) (R.pair (v x) q)) ∧
  (t = num R 3 → m p = neg R (m u)) ∧
  (t = num R 4 → m p = Con R (m x) (m q)) ∧
  (t = num R 5 → m p = ex R 5 R.zero (moved R s (R.S i) q)) ∧
  (t = num R 6 → m p = ex R 6 R.zero (m q))

theorem pr_moves (s : Bool) (h : PR a) (p : PR b) : PRPred (fun r z => Moves r s (a r z) (b r z)) := by
  have v := pr_numberAt s h p
  have t : PR (fun r z => if s then r.S (r.S (b r z)) else b r z) := by
    cases s; exact p; exact p.succ.succ
  exact ((p.lt h).imp (v.eq p)).and ((p.lt h).neg.imp (v.eq t))

theorem pr_origin (s : Bool) (i : PR a) (p : PR b) : PRPred (fun r z => Origin r s (a r z) (b r z)) := by
  have tag (k) := p.left.eq (pr_num k)
  have x := p.right.left
  have q := p.right.right
  have z := q.right
  have m := pr_moved s i p
  have F := pr_familyAt s z
  have v {k : Func} (h : PR k) := pr_numberAt s i h
  have u {k : Func} (h : PR k) := pr_moves s i h
  have t : PR (fun r y => let l := r.right (r.right (r.right (b r y)))
                           if s then r.S (r.S (r.S l)) else l) := by
    cases s; exact z; exact z.succ.succ.succ
  have eq := (u x).and ((u q).and (m.eq ((pr_num 0).pair ((v x).pair (v q)))))
  have elem := ((z.eq PR.zero).imp (F.eq PR.zero)).and (((z.eq PR.zero).neg.imp (F.eq t)).and
    (m.eq (pr_rel' PR.zero q.left F)))
  have rel := (u q.left).and ((u z).and (m.eq (pr_rel' x (v q.left) (v z))))
  have r := ((x.eq PR.zero).imp elem).and ((x.eq PR.zero).neg.imp rel)
  have mem := (u x).and (m.eq ((pr_num 2).pair ((v x).pair q)))
  have ng := m.eq (R5UpperTranslation.pr_neg (pr_moved s i p.right))
  have co := m.eq (pr_con (pr_moved s i x) (pr_moved s i q))
  have en := m.eq (R5UpperTranslation.pr_ex 5 PR.zero (pr_moved s i.succ q))
  have er := m.eq (R5UpperTranslation.pr_ex 6 PR.zero (pr_moved s i q))
  exact ((tag 0).imp eq).and (((tag 1).imp r).and (((tag 2).imp mem).and (((tag 3).imp ng).and
    (((tag 4).imp co).and (((tag 5).imp en).and ((tag 6).imp er))))))

theorem moved_std (s : Bool) (i : ℕ) (p : Formula) :
    moved M s i (formulaCode p) = formulaCode (change s i p) := by
  rw [moved,Prog.std]; simp only [T.pair_std,tag,val,Nat.unpair_pair,read_code]

theorem up_std (i x : ℕ) : upP.val M (Nat.pair i x) = up i x := by
  rw [Prog.std]; simp [tag,val]

theorem moves_std (s : Bool) (i x : ℕ) : Moves M s i x := by
  cases s
  · exact ⟨fun _ => rfl,fun _ => rfl⟩
  have e : numberAt M true i x = up i x := up_std i x
  unfold Moves
  rw [e]; unfold up; split <;> simp_all [T.succ_std]

theorem origin_std (s : Bool) (i : ℕ) (p : Formula) : Origin M s i (formulaCode p) := by
  unfold Origin
  simp only [proj₁,proj₂,tag,val,num_std,show (M).zero = 0 from rfl]
  cases p
  case' eq x y =>
    rw [show (formulaCode (.eq x y)).unpair = (0,Nat.pair x y) by rw [formulaCode,Nat.unpair_pair]]
  case' rel i x y =>
    rw [show (formulaCode (.rel i x y)).unpair = (1,Nat.pair i (Nat.pair x y)) by rw [formulaCode,Nat.unpair_pair]]
    cases i <;> cases y
  case' mem x y =>
    rw [show (formulaCode (.mem x y)).unpair = (2,Nat.pair x y) by rw [formulaCode,Nat.unpair_pair]]
  case' neg q =>
    rw [show (formulaCode (.neg q)).unpair = (3,formulaCode q) by rw [formulaCode,Nat.unpair_pair]]
  case' and q r =>
    rw [show (formulaCode (.and q r)).unpair = (4,Nat.pair (formulaCode q) (formulaCode r)) by rw [formulaCode,Nat.unpair_pair]]
  case' ex i q =>
    rw [show (formulaCode (.ex i q)).unpair = (5,Nat.pair i (formulaCode q)) by rw [formulaCode,Nat.unpair_pair]]
  case' exSet i q =>
    rw [show (formulaCode (.exSet i q)).unpair = (6,Nat.pair i (formulaCode q)) by rw [formulaCode,Nat.unpair_pair]]
  all_goals simp (disch:=decide) [moved_std,moves_std,T.succ_std]
  all_goals cases s <;> simp [change,low,put,Low.rename,Low.renameN,lift_up,numberAt,familyAt,up_std,topP.std,T.pair_std,topShift,GapNext.Weak.Syntax.skip] <;> rfl

def Trace (s : Bool) (p : α) := Syntax R R.zero p ∧
  ∀ k, k < R.S p → IsCode R k → ∀ i, i < R.S p → Origin R s i k

theorem pr_trace (s : Bool) (p : PR a) : PRPred (fun r z => Trace r s (a r z)) := by
  have x := (pr_origin s PR.id.right PR.id.left.right).allBound (p.succ.comp PR.id.left)
  refine ((pr_syntax PR.zero p).and (((pr_codeTest PR.id.right).imp x).allBound p.succ)).of_iff ?_
  intro N l z W r j
  simp only [Trace,r.left_pair,r.right_pair]

theorem trace_std (s : Bool) (p : Formula) : Trace M s (formulaCode p) := by
  refine ⟨syntax_std _ _,?_⟩
  intro k _ t i _
  have hk : formulaCode (read k) = k := (run_std canon k).mp t
  exact hk ▸ origin_std s i (read k)

open R5TranslateRows (add plus_zero plus_lt lower plus_step step_plus)
structure Cursor (s : Bool) (p i k : α) : Prop where
  ok : Trace R s p
  syn : Syntax R R.zero k
  inside : k ≤ p
  room : add R i k ≤ p

variable {R} {s : Bool} {p i k j : α}

theorem Trace.root (t : Trace R s p) : Cursor R s p R.zero p := by
  have w : ∀ x, add R R.zero x = x := by
    apply R.M.ind ((R5TranslateRows.fn_add R R.zero).eq R.M.idFn)
    · rw [← R.z,plus_zero]
    intro x h
    rw [← R.s,plus_step,h]
  exact ⟨t,t.1,le_rfl,(w _).le⟩

theorem Cursor.step (t : Cursor R s p i k) : Origin R s i k := by
  have lt : p < R.S p := by rw [R.s]; exact R.M.lt_next _
  exact t.ok.2 _ (t.inside.trans_lt lt) t.syn.1 _ (((lower R _ _).trans t.room).trans_lt lt)

theorem Cursor.down (t : Cursor R s p i k) (h : Child R k j) :
    Cursor R s p i j ∧ Cursor R s p (R.S i) j := by
  have l := h.1.le.trans t.inside
  have a := (plus_lt R i h.1).trans_le t.room
  refine ⟨⟨t.ok,t.syn.child R h,l,a.le⟩,⟨t.ok,t.syn.child R h,l,?_⟩⟩
  rw [step_plus,R.s]; exact (R.M.next _ _).mpr a
end
end R5TranslateLow
