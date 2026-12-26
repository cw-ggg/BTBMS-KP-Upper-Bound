import R5AdmissibleRootProgram
import R4LogicAux

/-! 从变长路径的同一张秩图读出每份原始声明程序的界。 -/
set_option autoImplicit false
namespace R5AdmissibleRoot
open OneY.PairPTO OneY.PairPTO.ACA OmegaY.PTO.Gap Ordinal Encodable

variable {c : Checker} {h : ℕ}

theorem extend_iff (c : Checker) (s : State) (u : List ℕ) (i : ℕ) :
    (tree c).valid s (u ++ [i]) ↔ (tree c).valid s u ∧ enabled c (u.foldl advance s) i := by
  induction u generalizing s with
  | nil => simp [tree]
  | cons a u ih =>
    rw [List.cons_append,KB.Branching.valid_cons,ih,KB.Branching.valid_cons,and_assoc]
    rfl

def ends (c : Checker) (h x : ℕ) (u : List ℕ) :=
  valid c u ∧ u.foldl advance root = atEnd h x

theorem head_valid (a : accepts c h) : valid c [h] := ⟨.inl ⟨rfl,a⟩,trivial⟩

theorem start (a : accepts c h) (x : ℕ) : ends c h x [h,x] :=
  ⟨⟨.inl ⟨rfl,a⟩,.inr (.inl rfl),trivial⟩,rfl⟩

theorem push {u : List ℕ} {x y t : ℕ} (e : ends c h y u) (w : cert h x y t) :
    ends c h x (u ++ [Nat.pair x t]) := by
  constructor
  · apply (extend_iff _ _ _ _).mpr
    refine ⟨e.1,?_⟩
    rw [e.2]
    exact .inr (.inr ⟨rfl,by simpa only [Nat.unpair_pair,atEnd] using w⟩)
  · rw [List.foldl_append,e.2]
    simp [advance,atEnd]

/-- 只需在可延长的有效节点处下降，同末点的不同路径可以有不同值。 -/
def Decreases (c : Checker) (f : List ℕ → Ordinal.{0}) :=
  ∀ u i, valid c u → valid c (u ++ [i]) → f (u ++ [i]) < f u

variable {f : List ℕ → Ordinal.{0}}

theorem select_end (d : Decreases c f) (a : accepts c h) :
    ∃ u : ℕ → List ℕ, (∀ x, ends c h x (u x)) ∧
      (∀ x, f (u x) < f [h]) ∧ (∀ x y, edge h x y → f (u x) < f (u y)) := by
  have wf : WellFounded (fun u v => f u < f v) := Ordinal.lt_wf.onFun
  choose u hu low using fun x => wf.has_min {v | ends c h x v} ⟨_,start a x⟩
  refine ⟨u,hu,fun x => ?_,fun x y l => ?_⟩
  · exact lt_of_le_of_lt (not_lt.mp (low x _ (start a x)))
      (d [h] x (head_valid a) (start a x).1)
  · obtain ⟨t,w⟩ := (cert_iff _ _ _).mpr l
    have e := push (hu y) w
    exact lt_of_le_of_lt (not_lt.mp (low x _ e)) (d _ _ (hu y).1 e.1)

theorem below_head (d : Decreases c f) (Q : Declared.Order) (p : ℕ)
    (a : c.verify p (program Q)) : Q.otp ≤ f [head p Q] := by
  have ok : accepts c (head p Q) := by simpa [accepts,head] using a
  obtain ⟨u,_,small,inc⟩ := select_end d ok
  apply R4Logic.rank_le Q (fun x => f (u x)) _ small
  intro x y l
  exact inc x y ((cert_iff _ _ _).mp ((cert_declared p Q x y).mpr l))

def Covers (c : Checker) (S : Declared.Order → Prop) := ∀ Q, S Q → ∃ p, c.verify p (program Q)

noncomputable def norm (S : Declared.Order → Prop) : Ordinal.{0} :=
  sSup {o | ∃ Q, S Q ∧ Q.otp = o}

variable {S : Declared.Order → Prop}

theorem at_root (d : Decreases c f) (v : Covers c S) : norm S ≤ f [] := by
  apply csSup_le'
  rintro _ ⟨Q,q,rfl⟩
  obtain ⟨p,a⟩ := v Q q
  have ok : accepts c (head p Q) := by simpa [accepts,head] using a
  exact (below_head d Q p a).trans (d [] _ trivial (head_valid ok)).le

noncomputable section
variable (k : Implementation c) (s : Sound c)

def position (u : List ℕ) : Ordinal.{0} := @typein _ (earlier c) (ordered s) (encode u)

theorem positions : Decreases c (position s) := by
  letI := ordered s
  exact fun _ _ b a => (typein_lt_typein _).mpr (child_lt a b)

theorem full_eq : (declared k s).otp = (H k s).otp := by
  letI := (H k s).wo
  letI := (declared k s).wo
  apply Eq.symm
  apply type_eq.mpr
  refine ⟨{ toFun := fun i => ⟨i,trivial⟩, invFun := Subtype.val,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := ?_ }⟩
  intro x y
  exact (congrFun (congrFun (named k s).2.2 x) y).to_iff

theorem root_strict : position s [] < (declared k s).otp := by
  rw [full_eq]
  letI := ordered s
  exact typein_lt_type (earlier c) _

theorem root_last : (declared k s).otp = position s [] + 1 := by
  rw [← Order.succ_eq_add_one]
  apply le_antisymm _ (Order.succ_le_of_lt (root_strict k s))
  rw [full_eq]
  letI := ordered s
  apply le_of_forall_lt
  intro o l
  obtain ⟨i,rfl⟩ := typein_surj (earlier c) l
  apply Order.lt_succ_of_le
  apply not_lt.mp
  intro t
  have g : good c (encode ([] : List ℕ)) := by
    simp only [good,read,Denumerable.ofNat_encode]; trivial
  rcases (typein_lt_typein (earlier c)).mp t with ⟨n,_⟩|⟨_,_,b⟩
  · exact n g
  · simp [read,KB.Before] at b

theorem strict (v : Covers c S) : norm S < (declared k s).otp :=
  (at_root (positions s) v).trans_lt (root_strict k s)

end
end R5AdmissibleRoot
