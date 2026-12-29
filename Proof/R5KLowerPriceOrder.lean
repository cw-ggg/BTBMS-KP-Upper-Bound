import R5KLowerPriceMoves

/-! Finite histories supply their own width bound. At this width only a
bounded prefix of each row is needed to see strict descent. -/
set_option autoImplicit false
namespace R5KLowerPrice
open BTBMS
open QB.History (Path Comparable comparable_below)
variable {u L : Nat} {X Y Z : W} {α : Type} {R : α → α → Prop}

def Short (R : α → α → Prop) (L : Nat) (x y : List α) :=
  x.length ≤ L ∧ y.length ≤ L ∧ List.Lex R x y

theorem shortWF (wf : WellFounded R) (L : Nat) : WellFounded (Short R L) := by
  induction L with
  | zero =>
    refine .intro fun x => .intro x ?_
    rintro y ⟨_,e,h⟩
    have g : x = [] := by simpa using e
    subst x; cases h
  | succ L ih =>
    have empty : Acc (Short R (L+1)) [] := .intro _ fun _ h => nomatch h.2.2
    refine .intro ?_
    rintro (_|⟨a,x⟩)
    · exact empty
    induction a using wf.induction generalizing x with
    | h a rec =>
      induction x using ih.induction with
      | h x sub =>
        refine .intro _ ?_
        rintro (_|⟨b,y⟩) ⟨hy,hx,e⟩
        · exact empty
        cases e with
        | rel h => exact rec b h y
        | cons h => exact sub y ⟨Nat.le_of_succ_le_succ hy,Nat.le_of_succ_le_succ hx,h⟩

def RowLT (L : Nat) : Column → Column → Prop :=
  InvImage (Short (InvImage (· < ·) code) L) (List.take L)

theorem rowWF : WellFounded (RowLT L) :=
  InvImage.wf _ (shortWF (InvImage.wf code Nat.lt_wfRel.wf) _)

theorem lexHead {x y : α} {s t : List α} (h : R x y) (P : List α) :
    List.Lex R (P ++ x :: s) (P ++ y :: t) := by
  induction P with
  | nil => exact .rel h
  | cons _ _ ih => exact .cons ih

theorem lexShort {P s t : Column} {a b c : Nat} {D : W} (h : b < a) (l : P.length < L) :
    RowLT L (P ++ pivot u D c b :: s) (P ++ pivot u D c a :: t) := by
  refine ⟨by simp,by simp,?_⟩
  rw [List.take_append,List.take_append,List.take_of_length_le l.le]
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (show L-P.length ≠ 0 by omega)
  rw [e,List.take_succ_cons,List.take_succ_cons]
  apply lexHead
  change code (_,glyph _ b) < code (_,glyph _ a)
  rwa [read,read]

theorem downEdge (e : Edge u L X Y) (le : X.length ≤ L) : Short (RowLT L) L Y X := by
  refine ⟨e.2,le,?_⟩
  cases e.1 with
  | @act D A V op =>
    cases op with
    | erase =>
      rw [List.append_nil]
      clear * - D A L
      induction D with
      | nil => exact .nil
      | cons _ _ ih => exact .cons ih
    | @cut P R c a b n hc hp _ lt =>
      obtain ⟨t,G,e⟩ := firstRow (u:=u) (D:=D) (P:=P) (c:=c) (a:=b) (n:=n)
      rw [e]
      exact lexHead (lexShort lt (by simp at le; omega)) _

theorem bounded (h : X.length ≤ L) (p : Walk u L X Y) (q : Walk u L X Z) :
    Comparable (Edge u L) Y Z := by
  induction X using (shortWF (rowWF (L:=L)) L).induction generalizing Y Z with
  | h X ih =>
    apply comparable_below branches _ p q
    intro T e A B
    exact ih T (downEdge e h) e.2

theorem comparable (p : Run u X Y) (q : Run u X Z) : Comparable (Move u) Y Z := by
  obtain ⟨n,h,g⟩ := bound p
  obtain ⟨m,_,k⟩ := bound q
  exact (bounded (h.trans (le_max_left n m)) (widen g (le_max_left ..))
    (widen k (le_max_right ..))).imp forget forget

end R5KLowerPrice
