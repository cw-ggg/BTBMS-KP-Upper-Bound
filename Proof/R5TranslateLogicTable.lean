import R5TranslateVerifiedJoin

/-! 命题检验在同一个界内允许保持前缀并任选下一位。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateLogic
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5UpperChecker R5UpperKB.Machine
open R5UpperTranslation Encodable
open Raw (PR PRPred Func)
noncomputable section
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
local notation "M" => RawModel.standardModel
variable {f g k : Func}

def peak (l : List (List Bool)) := l.foldr (fun u m => max (encode u) m) 0

theorem le_peak {l : List (List Bool)} {a} (h : a ∈ l) : encode a ≤ peak l := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl|t
    · exact le_max_left _ _
    exact (ih t).trans (le_max_right _ _)

def sizeP : Prog (fun n => peak (vals n)) := by
  apply build
  exact Primrec.list_foldr (h:=fun (_ : ℕ) z => max (encode z.1) z.2) pr_vals (Primrec.const 0)
    (.mk (Primrec.nat_max.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)))

def word (l : ℕ) := (decode (α:=List Bool) l).getD []
theorem pr_word : Primrec word := Primrec.option_getD.comp Primrec.decode (Primrec.const [])

def bitT : Test (fun z => (word (tag z)).getD (val z) false = true) :=
  test (Primrec.eq.comp (pr_get false (pr_word.comp pr_tag) pr_val) (Primrec.const true))

def valueT : Test (fun z => (read (val z)).boolEval (row (word (tag z))) = true) :=
  test (Primrec.eq.comp (pr_eval.comp ((pr_word.comp pr_tag).pair (pr_read.comp pr_val)))
    (Primrec.const true))

def tautT : Test (fun p => (read p).taut) := test (pr_taut.comp pr_read)

def Bit (l i : α) := Run R bitT (R.pair l i)
def Value (l i : α) := Run R valueT (R.pair l i)
def bound (p : α) := R.S (sizeP.val R (R.S p))

def Extend (b i l : α) := ∃ u, u < b ∧ Bit R u i ∧ (∀ j, j < i → (Bit R u j ↔ Bit R l j)) ∧
  ∃ v, v < b ∧ ¬Bit R v i ∧ (∀ j, j < i → (Bit R v j ↔ Bit R l j))

def Equation (l i : α) :=
  let t := R.left i
  let a := R.right i
  (t = num R 3 → (Value R l i ↔ ¬Value R l a)) ∧
  (t = num R 4 → (Value R l i ↔ Value R l (R.left a) ∧ Value R l (R.right a))) ∧
  (t ≠ num R 3 → t ≠ num R 4 → (Value R l i ↔ Bit R l i))

def Table (p : α) := Run R tautT p ∧ R.zero < bound R p ∧
  ∀ l, l < bound R p → Value R l p ∧ ∀ i, i < R.S p →
    Extend R (bound R p) i l ∧ (IsCode R i → Equation R l i)

theorem pr_bit (a : PR f) (b : PR g) : PRPred (fun r z => Bit r (f r z) (g r z)) :=
  pr_run bitT (a.pair b)

theorem pr_value (a : PR f) (b : PR g) : PRPred (fun r z => Value r (f r z) (g r z)) :=
  pr_run valueT (a.pair b)

theorem pr_prefix (a : PR f) (b : PR g) (c : PR k) : PRPred (fun r z =>
    ∀ j, j < f r z → (Bit r (g r z) j ↔ Bit r (k r z) j)) := by
  have u := pr_bit (b.comp PR.id.left) PR.id.right
  have v := pr_bit (c.comp PR.id.left) PR.id.right
  refine ((u.iff v).allBound a).of_iff ?_
  intro N l z W r i; simp only [r.left_pair,r.right_pair]

theorem pr_extend (a : PR f) (b : PR g) (c : PR k) : PRPred (fun r z =>
    Extend r (f r z) (g r z) (k r z)) := by
  have i := b.comp PR.id.left
  have v := (pr_bit PR.id.right (i.comp PR.id.left)).neg.and
    (pr_prefix (i.comp PR.id.left) PR.id.right (c.comp PR.id.left.left))
  have u := (pr_bit PR.id.right i).and ((pr_prefix i PR.id.right (c.comp PR.id.left)).and
    (v.exBound (a.comp PR.id.left)))
  refine (u.exBound a).of_iff ?_
  intro N l z W r i; simp only [Extend,r.left_pair,r.right_pair]

theorem pr_equation (a : PR f) (b : PR g) : PRPred (fun r z => Equation r (f r z) (g r z)) := by
  have t := b.left.eq (pr_num 3)
  have u := b.left.eq (pr_num 4)
  have h := pr_value a b
  exact (t.imp (h.iff (pr_value a b.right).neg)).and ((u.imp (h.iff
    ((pr_value a b.right.left).and (pr_value a b.right.right)))).and
    (t.neg.imp (u.neg.imp (h.iff (pr_bit a b)))))

theorem pr_table : PRPred Table := by
  have b := (sizeP.pr.comp PR.id.succ).succ
  have i := PR.id.right
  have l := PR.id.left.right
  have e := (pr_extend (b.comp PR.id.left.left) i l).and ((pr_codeTest i).imp (pr_equation l i))
  have j := ((pr_value i PR.id.left).and (e.allBound PR.id.left.succ)).allBound b
  refine ((pr_run tautT PR.id).and ((PR.zero.lt b).and j)).of_iff ?_
  intro N l z W r i; simp only [Table,bound,r.left_pair,r.right_pair]

theorem bit_std (l i : ℕ) : Bit M l i ↔ (word l).getD i false = true := by
  change Run M bitT (Nat.pair l i) ↔ _
  rw [run_std]; simp only [tag,val,Nat.unpair_pair]

theorem value_std (l : ℕ) (p : Formula) :
    Value M l (formulaCode p) ↔ p.boolEval (row (word l)) = true := by
  change Run M valueT (Nat.pair l (formulaCode p)) ↔ _
  rw [run_std]; simp only [tag,val,Nat.unpair_pair,read_code]

theorem equation_std (l : ℕ) (p : Formula) : Equation M l (formulaCode p) := by
  unfold Equation
  simp only [proj₁,proj₂,num_std,value_std,bit_std]
  cases p <;> simp [formulaCode,tag,val,value_std,Formula.boolEval,row]

theorem extend_std (p l i : ℕ) (h : i < p+1) : Extend M (bound M p) i l := by
  have e (t : Bool) : ∃ u, u < bound M p ∧ (word u).getD i false = t ∧
      ∀ j, j < i → (Bit M u j ↔ Bit M l j) := by
    obtain ⟨a,m,k⟩ := table (p+1) (fun j => if j=i then t else (word l).getD j false)
    have eq : word (encode a) = a := by simp [word]
    refine ⟨encode a,?_,?_,?_⟩
    · unfold bound; rw [Prog.std]; exact Nat.lt_succ_of_le (le_peak m)
    · rw [eq,k _ h,if_pos rfl]
    intro j r
    rw [bit_std,bit_std,eq,k _ (r.trans h),if_neg r.ne]
  obtain ⟨u,m,t,j⟩ := e true
  obtain ⟨v,n,f,k⟩ := e false
  exact ⟨u,m,(bit_std u i).mpr t,j,v,n,by rw [bit_std,f]; decide,k⟩

theorem table_std (p : Formula) : Table M (formulaCode p) ↔ p.taut := by
  rw [Table,run_std,read_code]
  refine ⟨And.left,fun h => ⟨h,Nat.succ_pos _,fun l _ => ⟨(value_std l p).mpr
    ((Formula.taut_iff p).mp h _),fun i k => ⟨extend_std _ l i k,fun t => ?_⟩⟩⟩⟩
  exact (show formulaCode (read i) = i from (run_std canon _).mp t) ▸ equation_std l (read i)

end
end R5TranslateLogic
