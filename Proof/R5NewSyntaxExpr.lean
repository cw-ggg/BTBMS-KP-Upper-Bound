import R5NewSyntaxChart
import R5NewGraph

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600
namespace R5NewSyntax
open GapStudy.ThreeSort GapStudy.Refutation R5NewStation

/-! 变量按引入时的深度记录。当前深度本身引用缺省元，填满未用的参数。 -/
namespace FO
abbrev E := ℕ → Term
abbrev P := ℕ → Sentence
def var (i : ℕ) : E := fun j => .var (j - (i+1))
def blank : E := Term.var
def op (k : Fn) (a b c e f : E) : E := fun j => .app k.code (a j) (b j) (c j) (e j) (f j)
def test (k : Pr) (a b c e f : E) : P := fun j => .pred k.code (a j) (b j) (c j) (e j) (f j)
def eq (a b : E) : P := fun j => .eq (a j) (b j)
def both (a b : P) : P := fun j => .and (a j) (b j)
def no (a : P) : P := fun j => .neg (a j)
def imp (a b : P) := no (both a (no b))
def iff (a b : P) := both (imp a b) (imp b a)
def either (a b : P) := no (both (no a) (no b))
def all (p : E → P) : P := fun j => .all (p (var j) (j+1))
def ex (p : E → P) := no (all fun z => no (p z))
def yes := eq blank blank
def bad := no yes

def zero := op (.zero) blank blank blank blank blank
def succ (n : E) := op (.succ) n blank blank blank blank
def unit (w : E) := op (.unit) w blank blank blank blank
def comp (w v u f g : E) := op (.comp) w v u f g
def mapR (w v f x : E) := op (.mapR) w v f x blank
def mapF (w v f y : E) := op (.mapF) w v f y blank
def mapA (w v f a : E) := op (.mapA) w v f a blank
def mapT (w v f t : E) := op (.mapT) w v f t blank
def readN (i : ℕ) (w a : E) := op (.readN i) w a blank blank blank
def readR (i : ℕ) (w a : E) := op (.readR i) w a blank blank blank
def readF (i : ℕ) (w a : E) := op (.readF i) w a blank blank blank
def number (w a n : E) := op (.number) w a n blank blank
def real (w a x : E) := op (.real) w a x blank blank
def fam (w a y : E) := op (.fam) w a y blank blank
def flag (w : E) := op (.flag) w blank blank blank blank
def isW (z : E) := test (.isW) z blank blank blank blank
def allW (p : E → P) := all fun z => imp (isW z) (p z)
def exW (p : E → P) := ex fun z => both (isW z) (p z)
def isN (z : E) := test (.isN) z blank blank blank blank
def allN (p : E → P) := all fun z => imp (isN z) (p z)
def exN (p : E → P) := ex fun z => both (isN z) (p z)
def isH (w v z : E) := test (.isH) w v z blank blank
def allH (w v : E) (p : E → P) := all fun z => imp (isH w v z) (p z)
def exH (w v : E) (p : E → P) := ex fun z => both (isH w v z) (p z)
def isR (w z : E) := test (.isR) w z blank blank blank
def allR (w : E) (p : E → P) := all fun z => imp (isR w z) (p z)
def exR (w : E) (p : E → P) := ex fun z => both (isR w z) (p z)
def isF (w z : E) := test (.isF) w z blank blank blank
def allF (w : E) (p : E → P) := all fun z => imp (isF w z) (p z)
def exF (w : E) (p : E → P) := ex fun z => both (isF w z) (p z)
def isA (w z : E) := test (.isA) w z blank blank blank
def allA (w : E) (p : E → P) := all fun z => imp (isA w z) (p z)
def exA (w : E) (p : E → P) := ex fun z => both (isA w z) (p z)
def isT (w z : E) := test (.isT) w z blank blank blank
def allT (w : E) (p : E → P) := all fun z => imp (isT w z) (p z)
def exT (w : E) (p : E → P) := ex fun z => both (isT w z) (p z)
def rel (i : ℕ) (n j : E) := test (.rel i) n j blank blank blank
def chi (n j : E) := test (.chi) n j blank blank blank
def pay (i : ℕ) (w : E) := test (.pay i) w blank blank blank blank
def mem (w n x : E) := test (.mem) w n x blank blank
def elem (w x y : E) := test (.elem) w x y blank blank
def mark (i : ℕ) (w t a : E) := test (.mark i) w t a blank blank
def vote (p : Gate) (w t a : E) := test (.vote p) w t a blank blank
def authN (l : Low) (w x a : E) := test (.authN l) w x a blank blank
def authR (k : ℕ) (l : Low) (w y a : E) := test (.authR k l) w y a blank blank

variable {M : Model} (d : M.U) (a : List M.U)
def val (t : E) : M.U := (t a.length).eval M d a
def sat (p : P) := (p a.length).holds M d a

theorem val_op (k : Fn) (w x y z t : E) : val d a (op k w x y z t) =
    M.op k (val d a w) (val d a x) (val d a y) (val d a z) (val d a t) := rfl
theorem sat_test (k : Pr) (w x y z t : E) : sat d a (test k w x y z t) ↔
    M.test k (val d a w) (val d a x) (val d a y) (val d a z) (val d a t) := Iff.rfl
theorem val_blank : val d a blank = d := by simp [val,blank,Term.eval,List.getD]
theorem val_var (i : ℕ) : val d a (var i) = a.getD (a.length - (i+1)) d := rfl
theorem sat_eq (x y : E) : sat d a (eq x y) ↔ val d a x = val d a y := Iff.rfl
theorem sat_both (p q : P) : sat d a (both p q) ↔ sat d a p ∧ sat d a q := Iff.rfl
theorem sat_no (p : P) : sat d a (no p) ↔ ¬sat d a p := Iff.rfl
theorem sat_yes : sat d a yes := rfl
theorem sat_bad : ¬sat d a bad := fun h => h rfl
theorem sat_imp (p q : P) : sat d a (imp p q) ↔ (sat d a p → sat d a q) := by
  simp only [imp,sat_no,sat_both,not_and,not_not]
theorem sat_iff (p q : P) : sat d a (iff p q) ↔ (sat d a p ↔ sat d a q) := by
  simp only [iff,sat_both,sat_imp,iff_iff_implies_and_implies]
theorem sat_either (p q : P) : sat d a (either p q) ↔ sat d a p ∨ sat d a q := by
  simp only [either,sat_no,sat_both,not_and_or,not_not]
theorem sat_all (p : E → P) : sat d a (all p) ↔ ∀ z, sat d (z::a) (p (var a.length)) := Iff.rfl
theorem sat_ex (p : E → P) : sat d a (ex p) ↔ ∃ z, sat d (z::a) (p (var a.length)) := by
  simp only [ex,sat_no,sat_all,not_forall,not_not]
theorem all_guard {X Y : Type} (f : X → Y) (p : Y → Prop) :
    (∀ z, (∃ y, f y = z) → p z) ↔ ∀ y, p (f y) := by
  constructor
  · exact fun h y => h _ ⟨y,rfl⟩
  rintro h _ ⟨y,rfl⟩
  exact h y
theorem ex_guard {X Y : Type} (f : X → Y) (p : Y → Prop) :
    (∃ z, (∃ y, f y = z) ∧ p z) ↔ ∃ y, p (f y) := by
  constructor
  · rintro ⟨_,⟨y,rfl⟩,h⟩; exact ⟨y,h⟩
  rintro ⟨y,h⟩
  exact ⟨_,⟨y,rfl⟩,h⟩

end FO
end R5NewSyntax
