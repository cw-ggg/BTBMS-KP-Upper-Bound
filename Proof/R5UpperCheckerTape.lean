import R5UpperChecker
import R5AdmissibleSemanticsProof

/-! 从末行在前的外部列表，读出与 Tape.Prior 方向一致的行号和严格前提。 -/
set_option autoImplicit false
namespace R5UpperChecker
open OneY.PairPTO.ACA.Second
noncomputable section

/-- 行号从零开始。公式及模式见证都保留下来。 -/
def At (l : Rows) (i : ℕ) (p : Formula) (a : Aux) := l.reverse[i]? = some (p,a)
def Prior (l : Rows) (i : ℕ) (p : Formula) := ∃ j < i, ∃ a, At l j p a

theorem at_lt {l : Rows} {i : ℕ} {p : Formula} {a : Aux} (h : At l i p a) : i < l.length := by
  have g := List.getElem?_eq_some_iff.mp h
  simpa using g.choose

theorem at_old {l : Rows} (r : Line) {i : ℕ} (h : i < l.length) (p : Formula) (a : Aux) :
    At (r::l) i p a ↔ At l i p a := by
  unfold At
  rw [List.reverse_cons,List.getElem?_append_left (by simpa using h)]

@[simp] theorem at_final (l : Rows) (p : Formula) (a : Aux) (q : Formula) (b : Aux) :
    At ((p,a)::l) l.length q b ↔ p = q ∧ a = b := by
  simp [At]

theorem prior_old (l : Rows) (r : Line) (i : ℕ) (h : i ≤ l.length) :
    Prior (r::l) i = Prior l i := by
  funext p
  exact propext (exists_congr fun j => and_congr_right fun e =>
    exists_congr fun b => at_old r (lt_of_lt_of_le e h) p b)

theorem prior_final (l : Rows) : Prior l l.length = seen l := by
  funext p
  apply propext
  constructor
  · rintro ⟨i,_,a,h⟩
    exact List.mem_map.mpr ⟨(p,a),List.mem_reverse.mp (List.mem_of_getElem? h),rfl⟩
  intro h
  obtain ⟨⟨q,a⟩,m,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,e⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mpr m)
  exact ⟨i,at_lt e,a,e⟩

def Indexed (l : Rows) := ∀ i p a, At l i p a → Step (Prior l i) a p

theorem indexed (l : Rows) : Checked l ↔ Indexed l := by
  induction l with
  | nil => exact ⟨fun _ _ _ _ h => (Nat.not_lt_zero _ (at_lt h)).elim,fun _ => trivial⟩
  | cons r l ih =>
    rcases r with ⟨p,a⟩
    rw [Checked,ih]
    constructor
    · rintro ⟨m,k⟩ i q b h
      have t := Nat.le_of_lt_succ (at_lt h)
      rw [prior_old _ _ _ t]
      rcases Nat.lt_or_eq_of_le t with u|rfl
      · exact k _ _ _ ((at_old _ u q b).mp h)
      obtain ⟨rfl,rfl⟩ := (at_final _ _ _ _ _).mp h
      rw [prior_final]
      exact m
    intro h
    constructor
    · have m := h l.length p a (by simp)
      rwa [prior_old _ _ _ le_rfl,prior_final] at m
    intro i q b u
    have m := h i q b ((at_old _ (at_lt u) q b).mpr u)
    rwa [prior_old _ _ _ (at_lt u).le] at m

theorem accepted_rows (n e : ℕ) : checker.verify n e ↔
    Encodable.encode (payload n) = n ∧ Indexed (rows n e) ∧
      At (rows n e) (payload n).2.length (last e) (payload n).1 := by
  change (_ ∧ Checked (rows n e)) ↔ _
  rw [indexed]
  simp only [rows,at_final,and_self,and_true]

/-! 消去规则不能只把前件加上存在量词。先全称化，然后用量词分配式和 MP。 -/
open Formula GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain (S)

inductive Law : Formula → Prop where
  | num (x : ℕ) (b c : Formula) (h : ¬c.free false x) :
      Law (.imp (.all x (b.imp c)) (.imp (.ex x b) c))
  | set (x : ℕ) (b c : Formula) (h : ¬c.free true x) :
      Law (.imp (.allSet x (b.imp c)) (.imp (.exSet x b) c))

theorem law_valid {p : Formula} (l : Law p) {U : Type} (W : ℕ → U → U → Prop)
    (D : (U → Prop) → Prop) : Valid W D p := by
  intro ρ η _
  cases l with
  | num x b c h =>
    rw [real_imp,real_all,real_imp,Real]
    rintro u ⟨v,m⟩
    exact (real_update h v).mp ((real_imp _ _).mp (u v) m)
  | set x b c h =>
    rw [real_imp,real_allSet,real_imp,Real]
    rintro u ⟨v,d,m⟩
    exact (real_updateSet h v).mp ((real_imp _ _).mp (u v d) m)

def Leaf (p : Formula) := p ∈ base ∨ p ∈ S ∨ Logical p ∨ Law p

def General (b p : Formula) := ∃ x, p = Formula.all x b ∨ p = Formula.allSet x b

/-- 和内部表一样只保留叶、分离和全称化，公式仍是外部原语言。 -/
noncomputable def Flat : List Formula → Prop
  | [] => True
  | p::l => (Leaf p ∨ (∃ q ∈ l, q.imp p ∈ l) ∨ (∃ q ∈ l, General q p)) ∧ Flat l

private theorem expand_elim (l : List Formula) (t : Flat l) {b p g : Formula}
    (m : b ∈ l) (u : General b g) (v : Law (g.imp p)) : Flat (p::g.imp p::g::l) :=
  ⟨.inr (.inl ⟨g,by simp,by simp⟩),.inl (.inr (.inr (.inr v))),.inr (.inr ⟨b,m,u⟩),t⟩

theorem expand {l : Rows} (h : Checked l) : ∃ k, Flat k ∧ ∀ p, seen l p → p ∈ k := by
  induction l with
  | nil => exact ⟨[],trivial,by simp [seen]⟩
  | cons r l ih =>
    obtain ⟨k,t,u⟩ := ih h.2
    rcases r with ⟨p,x,y,b,c⟩
    suffices ∃ j, Flat (p::j ++ k) by
      obtain ⟨j,m⟩ := this
      refine ⟨_,m,fun q e => ?_⟩
      rcases List.mem_cons.mp e with rfl|d
      · exact List.mem_cons_self
      exact List.mem_append_right _ (u _ d)
    rcases h.1 with e|e|e|⟨m,n⟩|⟨m,n⟩|⟨m,⟨a,rfl⟩|⟨a,rfl⟩⟩
    · exact ⟨[],.inl (.inl ((number_iff _).mp ⟨_,e⟩)),t⟩
    · exact ⟨[],.inl (.inr (.inl ((sorts_iff _).mp ⟨_,e⟩))),t⟩
    · exact ⟨[],.inl (.inr (.inr (.inl ((logic_iff _).mp ⟨_,e⟩)))),t⟩
    · exact ⟨[],.inr (.inl ⟨_,u _ m,u _ n⟩),t⟩
    · exact ⟨[],.inr (.inr ⟨_,u _ m,x,n⟩),t⟩
    · let g := Formula.all x (b.imp c)
      exact ⟨[g.imp ((Formula.ex x b).imp c),g],expand_elim k t (u _ m) ⟨x,.inl rfl⟩ (.num x b c a)⟩
    · let g := Formula.allSet x (b.imp c)
      exact ⟨[g.imp ((Formula.exSet x b).imp c),g],expand_elim k t (u _ m) ⟨x,.inr rfl⟩ (.set x b c a)⟩

theorem verified_flat {n e : ℕ} (h : checker.verify n e) :
    ∃ k, Flat k ∧ last e ∈ k := by
  obtain ⟨k,t,u⟩ := expand (l:=rows n e) h.2
  exact ⟨k,t,u _ List.mem_cons_self⟩

open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open R5AdmissibleSemantics

variable {U : Type} {V : Relation U} {P : Tape U} {ω : U} {Ax : U → U → Prop}

/-- 标准源表的局部接线条件。允许按使用处为在先公式选择不同的副本。
这里只要求同元数的蕴涵构造、末槽全称化和固定叶类的识别，不假定行的真值。 -/
def Wiring (P : Tape U) (V : Relation U) (ω : U) (Ax : U → U → Prop)
    (k : List Formula) (i n f : U) :=
  ∃ (u l : List Formula) (p : Formula) (a b : Formula → U),
    k = u ++ p::l ∧
    (∀ q ∈ l, P.Prior V ω i (a q) (b q)) ∧
    (Leaf p → PropAx V n f ∨ Ax n f) ∧
    (∀ q ∈ l, q.imp p ∈ l → a q = n ∧ a (q.imp p) = n ∧ Imp V n (b (q.imp p)) (b q) f) ∧
    (∀ q ∈ l, General q p → Gen V n f (a q) (b q))

theorem drop_flat {u k : List Formula} (h : Flat (u ++ k)) : Flat k := by
  induction u with
  | nil => exact h
  | cons _ _ ih => exact ih h.2

theorem to_tape {k : List Formula} (t : Flat k) (len : Mem V P.length ω)
    (w : ∀ i n f, P.At V ω i n f → Parse.Well V f n ∧ Wiring P V ω Ax k i n f) :
    P.Checked V ω Ax := by
  refine ⟨len,?_⟩
  intro i n f h
  obtain ⟨wf,u,l,p,a,b,rfl,r,e,m,g⟩ := w _ _ _ h
  refine ⟨wf,?_⟩
  rcases (drop_flat (u:=u) t).1 with j|⟨q,z,o⟩|⟨q,z,o⟩
  · exact (e j).imp_right Or.inl
  · obtain ⟨v,y,d⟩ := m q z o
    exact .inr (.inr (.inl ⟨_,_,v ▸ r _ z,y ▸ r _ o,d⟩))
  exact .inr (.inr (.inr ⟨_,_,r _ z,g q z o⟩))

end
end R5UpperChecker
