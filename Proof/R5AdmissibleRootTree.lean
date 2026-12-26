import R5UpperWord
import OneYTruth.PairPTO.KBCode
import OneYTruth.Gap.DomainCode

/-! 证明头、带界肯定计算、带公共空根的有限路径和全数域比较。 -/
set_option autoImplicit false
namespace R5AdmissibleRoot
open OneY.PairPTO OneY.PairPTO.ACA OmegaY.PTO.Gap
open Nat.Partrec (Code)
open Encodable Denumerable

/-- 只给定句法检验。第二个输入是域程序与比较程序的配对码。 -/
structure Checker where
  verify : ℕ → ℕ → Prop
  pr : PrimrecRel verify

def program (Q : Declared.Order) : ℕ := Nat.pair (Q.dom.elim 0 Nat.succ) Q.rel

def head (p : ℕ) (Q : Declared.Order) : ℕ := Nat.pair p (program Q)

def accepts (c : Checker) (h : ℕ) := c.verify h.unpair.1 h.unpair.2

def tag (h : ℕ) := h.unpair.2.unpair.1

def rel (h : ℕ) := h.unpair.2.unpair.2

def dom (h : ℕ) : Option ℕ := if tag h = 0 then none else some (tag h - 1)

def edge (h : ℕ) := Descent.restrict standard (dom h) (rel h)

theorem head_spec (p : ℕ) (Q : Declared.Order) :
    dom (head p Q) = Q.dom ∧ rel (head p Q) = Q.rel := by
  cases e : Q.dom <;> simp [dom, tag, rel, head, program, e]

/-- 一个燃料界让检验器重算肯定记录，包括搜索跳过的输入。 -/
def yes (e x y k : ℕ) := Code.evaln k (ofNat Code e) (Nat.pair x y) = some 1

def member (h x k : ℕ) := tag h = 0 ∨ yes (tag h - 1) x x k

def cert (h x y t : ℕ) := member h x t.unpair.1 ∧ member h y t.unpair.2.unpair.1 ∧
  yes (rel h) x y t.unpair.2.unpair.2

theorem member_iff (h x : ℕ) : (∃ k, member h x k) ↔ Descent.inside standard (dom h) x := by
  by_cases z : tag h = 0
  · simp [dom,z,Descent.inside,member]
  · simp only [dom,z,if_false,Descent.inside,member,false_or]; rfl

theorem cert_iff (h x y : ℕ) : (∃ t, cert h x y t) ↔ edge h x y := by
  unfold edge Descent.restrict
  rw [← member_iff, ← member_iff]
  constructor
  · rintro ⟨t,a,b,d⟩
    exact ⟨⟨_,a⟩,⟨_,b⟩,⟨_,d⟩⟩
  · rintro ⟨⟨i,a⟩,⟨j,b⟩,⟨k,d⟩⟩
    exact ⟨Nat.pair i (Nat.pair j k), by simp only [cert,Nat.unpair_pair]; exact ⟨a,b,d⟩⟩

theorem cert_declared (p : ℕ) (Q : Declared.Order) (x y : ℕ) :
    (∃ t, cert (head p Q) x y t) ↔ Descent.restrict standard Q.dom Q.rel x y := by
  rw [cert_iff,edge,(head_spec p Q).1,(head_spec p Q).2]

abbrev State := ℕ × ℕ × ℕ
def root : State := (0,0,0)
def atHead (h : ℕ) : State := (1,h,0)
def atEnd (h x : ℕ) : State := (2,h,x)

def advance (s : State) (i : ℕ) : State :=
  if s.1 = 0 then atHead i else if s.1 = 1 then atEnd s.2.1 i else atEnd s.2.1 i.unpair.1

def enabled (c : Checker) (s : State) (i : ℕ) : Prop :=
  (s.1 = 0 ∧ accepts c i) ∨ s.1 = 1 ∨
    (s.1 = 2 ∧ cert s.2.1 i.unpair.1 s.2.2 i.unpair.2)

def step (c : Checker) (b a : State) := ∃ i, enabled c a i ∧ advance a i = b

def tree (c : Checker) : KB.Branching (step c) := ⟨advance,enabled c,Iff.rfl⟩

def valid (c : Checker) := (tree c).valid root

def read (n : ℕ) := ofNat (List ℕ) n

def good (c : Checker) (n : ℕ) := valid c (read n)

/-- 无效码排在有效码之前，内部按自然数序。 -/
def earlier (c : Checker) (i j : ℕ) :=
  (¬good c i ∧ (good c j ∨ i < j)) ∨ (good c i ∧ good c j ∧ KB.Before (read i) (read j))

variable {c : Checker}

theorem compare_valid {u v : List ℕ} (a : valid c u) (b : valid c v) :
    earlier c (encode u) (encode v) ↔ KB.Before u v := by
  simp [earlier,good,read,a,b]

theorem spelling (u v : List ℕ) : KB.Before u v ↔
    R5UpperWord.Earlier (R5UpperWord.spell u) (R5UpperWord.spell v) := by
  change KB.Before u v ↔ R5UpperWord.spell u < R5UpperWord.spell v
  induction u generalizing v with
  | nil => cases v <;> simp [KB.Before,R5UpperWord.spell,List.cons_lt_cons_iff]
  | cons a u ih =>
    cases v with
    | nil => simp [KB.Before,R5UpperWord.spell,List.cons_lt_cons_iff]
    | cons b v => simp only [KB.Before,R5UpperWord.spell_cons,List.cons_lt_cons_iff,
        lt_self_iff_false, true_and, false_or, ih, eq_self]

theorem child_lt {u : List ℕ} {i : ℕ} (a : valid c (u ++ [i])) (b : valid c u) :
    earlier c (encode (u ++ [i])) (encode u) :=
  (compare_valid a b).mpr ((spelling _ _).mpr (R5UpperWord.spell_extend u i))

def Sound (c : Checker) := ∀ h, accepts c h → WellFounded (edge h)

theorem sound_of_uniform {β : Type} {r : β → β → Prop} (wf : WellFounded r)
    (f : List ℕ → β) (mono : ∀ u v, R5UpperWord.Domain (accepts c) edge u →
      R5UpperWord.Domain (accepts c) edge v → R5UpperWord.Earlier u v → r (f u) (f v)) :
    Sound c := R5UpperWord.transfer _ _ wf f mono

theorem accessible (s : Sound c) : Acc (step c) root := by
  constructor
  rintro _ ⟨h,ok,rfl⟩
  have a : accepts c h := by simpa [enabled,root] using ok
  change Acc (step c) (atHead h)
  constructor
  rintro _ ⟨x,_,rfl⟩
  change Acc (step c) (atEnd h x)
  induction x using (s h a).induction with
  | h x ih =>
    constructor
    rintro _ ⟨i,t,rfl⟩
    have w : cert h i.unpair.1 x i.unpair.2 := by simpa [enabled,atEnd] using t
    exact ih _ ((cert_iff _ _ _).mp ⟨_,w⟩) (.inr (.inl rfl))

theorem ordered (s : Sound c) : IsWellOrder ℕ (earlier c) where
  wf := by
    have bad (j : ℕ) : ¬ good c j → Acc (earlier c) j := by
      induction j using Nat.strong_induction_on with
      | h j ih =>
        intro n
        constructor
        rintro i (⟨b,h|h⟩|⟨_,g,_⟩)
        · exact (n h).elim
        · exact ih i h b
        · exact (n g).elim
    have fine (q : (tree c).Node root) : Acc (earlier c) (encode q.val) := by
      induction q using ((tree c).order (accessible s)).wf.induction with
      | h q ih =>
        constructor
        rintro i (⟨b,_⟩|⟨g,_,l⟩)
        · exact bad i b
        · simp only [read,ofNat_encode] at l
          simpa only [read,encode_ofNat] using ih ⟨read i,g⟩ l
    constructor
    intro i
    by_cases h : good c i
    · simpa only [read,encode_ofNat] using fine ⟨read i,h⟩
    · exact bad i h
  trichotomous i j a b := by
    by_cases x : good c i <;> by_cases y : good c j
    · rcases KB.Before.trichotomy (read i) (read j) with l|l|l
      · exact (a (.inr ⟨x,y,l⟩)).elim
      · simpa only [read,encode_ofNat] using congrArg encode l
      · exact (b (.inr ⟨y,x,l⟩)).elim
    · exact (b (.inl ⟨y,.inl x⟩)).elim
    · exact (a (.inl ⟨x,.inl y⟩)).elim
    · exact Nat.le_antisymm (Nat.le_of_not_gt fun l => b (.inl ⟨y,.inr l⟩))
        (Nat.le_of_not_gt fun l => a (.inl ⟨x,.inr l⟩))

end R5AdmissibleRoot
