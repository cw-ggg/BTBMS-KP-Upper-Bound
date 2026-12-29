import R5NewSyntaxCore

/-! 单域五元函数和谓词的关系化。二元表是等号，五元表是谓词，六元表是函数图。
新引入的量词只平移原项的自由变量。原公式即使含越界变量也保持解释。 -/
set_option autoImplicit false
namespace R5NewGraph
open R5NewSyntax R5NewLogic

variable {U : Type}

def dual : Form → Form
  | .pos k is => .neg k is
  | .neg k is => .pos k is
  | .and p q => .or (dual p) (dual q)
  | .or p q => .and (dual p) (dual q)
  | .all p => .ex (dual p)
  | .ex p => .all (dual p)

theorem holds_dual (R : Relations U) (x : U) (a : List U) (p : Form) :
    (dual p).holds R x a ↔ ¬p.holds R x a := by
  induction p generalizing a <;> simp_all only [dual, Form.holds, not_not,
    not_and_or, not_or, not_forall, not_exists]

def same (i j : ℕ) := Form.pos 0 [i,j]

def ex5 (p : Form) := Form.ex (.ex (.ex (.ex (.ex p))))

/-- 在 n 个辅助变量之下，要求位置 i 储存原项的值。 -/
def value : Term → ℕ → ℕ → Form
  | .var j, n, i => same i (n+j)
  | .app k a b c d e, n, i => ex5 <|
      .and (value a (n+5) 0) <| .and (value b (n+5) 1) <|
      .and (value c (n+5) 2) <| .and (value d (n+5) 3) <|
      .and (value e (n+5) 4) (.pos k [0,1,2,3,4,i+5])

def compile : Sentence → Form
  | .eq a b => .ex (.ex (.and (value a 2 0) (.and (value b 2 1) (same 0 1))))
  | .pred k a b c d e => ex5 <|
      .and (value a 5 0) <| .and (value b 5 1) <|
      .and (value c 5 2) <| .and (value d 5 3) <|
      .and (value e 5 4) (.pos k [0,1,2,3,4])
  | .and p q => .and (compile p) (compile q)
  | .neg p => dual (compile p)
  | .all p => .all (compile p)

structure Represents (R : Relations U) (M : Model) (π : U → M.U) : Prop where
  onto : Function.Surjective π
  eq : ∀ a b, R 0 [a,b] ↔ π a = π b
  pred : ∀ k a b c d e, R k [a,b,c,d,e] ↔ M.pred k (π a) (π b) (π c) (π d) (π e)
  fn : ∀ k a b c d e y, R k [a,b,c,d,e,y] ↔ π y = M.fn k (π a) (π b) (π c) (π d) (π e)

namespace Represents
variable {R : Relations U} {M : Model} {π : U → M.U} (h : Represents R M π)
include h

private theorem witnesses (a b c d e : M.U) (P : M.U → M.U → M.U → M.U → M.U → Prop) :
    (∃ w v u t s, π s = a ∧ π t = b ∧ π u = c ∧ π v = d ∧ π w = e ∧
      P (π s) (π t) (π u) (π v) (π w)) ↔ P a b c d e := by
  constructor
  · rintro ⟨w,v,u,t,s,rfl,rfl,rfl,rfl,rfl,hp⟩
    exact hp
  intro hp
  obtain ⟨s,rfl⟩ := h.onto a
  obtain ⟨t,rfl⟩ := h.onto b
  obtain ⟨u,rfl⟩ := h.onto c
  obtain ⟨v,rfl⟩ := h.onto d
  obtain ⟨w,rfl⟩ := h.onto e
  exact ⟨w,v,u,t,s,rfl,rfl,rfl,rfl,rfl,hp⟩

theorem term (x : U) (l : List U) (t : Term) (n i : ℕ) :
    (value t n i).holds R x l ↔ π (l.getD i x) = t.eval M (π x) ((l.drop n).map π) := by
  induction t generalizing l n i with
  | var j =>
    simp only [value,same,Form.holds,args,List.map_cons,List.map_nil,h.eq,Term.eval,
      List.getD_map]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_drop]
  | app k a b c d e ha hb hc hd he =>
    simp only [value,ex5,Form.holds,ha,hb,hc,hd,he,args,List.map_cons,List.map_nil,
      List.getD_cons_zero,List.getD_cons_succ,List.drop_succ_cons,h.fn,Term.eval]
    exact h.witnesses _ _ _ _ _ (fun a b c d e => π (l.getD i x) = M.fn k a b c d e)

theorem formula (x : U) (p : Sentence) (l : List U) :
    p.holds M (π x) (l.map π) ↔ (compile p).holds R x l := by
  induction p generalizing l with
  | eq a b =>
    simp only [Sentence.holds,compile,same,Form.holds,h.term,args,List.map_cons,List.map_nil,
      List.getD_cons_zero,List.getD_cons_succ,List.drop_succ_cons,List.drop_zero,h.eq]
    constructor
    · intro eq
      obtain ⟨s,hs⟩ := h.onto (a.eval M (π x) (l.map π))
      exact ⟨s,s,hs,hs.trans eq,rfl⟩
    rintro ⟨t,s,hs,ht,eq⟩
    exact hs.symm.trans (eq.trans ht)
  | pred k a b c d e =>
    simp only [Sentence.holds,compile,ex5,Form.holds,h.term,args,List.map_cons,List.map_nil,
      List.getD_cons_zero,List.getD_cons_succ,List.drop_succ_cons,List.drop_zero,h.pred]
    exact (h.witnesses _ _ _ _ _ (M.pred k)).symm
  | and p q hp hq => exact and_congr (hp l) (hq l)
  | neg p hp => rw [Sentence.holds,compile,holds_dual,hp]
  | all p hp =>
    rw [Sentence.holds,compile,Form.holds,h.onto.forall]
    exact forall_congr' (fun y => hp (y :: l))

end Represents

def imp (p q : Form) := Form.or (dual p) q

theorem holds_imp (R : Relations U) (x : U) (l : List U) (p q : Form) :
    (imp p q).holds R x l ↔ (p.holds R x l → q.holds R x l) := by
  rw [imp, Form.holds, holds_dual, imp_iff_not_or]

def all5 (p : Form) := Form.all (.all (.all (.all (.all p))))

def equivalence : Form :=
  .and (.all (same 0 0)) <| .and (.all (.all (imp (same 1 0) (same 0 1)))) <|
    .all (.all (.all (imp (same 2 1) (imp (same 1 0) (same 2 0)))))

/-- 两组输入分别占 5 到 9 和 0 到 4。 -/
def agree (p : Form) : Form :=
  imp (same 5 0) <| imp (same 6 1) <| imp (same 7 2) <| imp (same 8 3) <| imp (same 9 4) p

def laws (k : ℕ) : Form :=
  .and equivalence <|
  .and (all5 (.ex (.pos k [1,2,3,4,5,0]))) <|
  .and (.all (.all (all5 <| imp (.pos k [0,1,2,3,4,6]) <|
    imp (.pos k [0,1,2,3,4,5]) (same 6 5)))) <|
  .and (all5 <| all5 <| agree <|
    imp (.pos k [5,6,7,8,9]) (.pos k [0,1,2,3,4])) <|
  .all (.all (all5 <| all5 <| agree <| imp (same 11 10) <|
    imp (.pos k [5,6,7,8,9,11]) (.pos k [0,1,2,3,4,10])))

def translate (T : R5NewSyntax.Theory) : R5NewLogic.Theory :=
  fun i => .and (laws i) (compile (T i))

def Laws (R : Relations U) (k : ℕ) : Prop :=
  ((∀ a, R 0 [a,a]) ∧ (∀ a b, R 0 [a,b] → R 0 [b,a]) ∧
    (∀ a b c, R 0 [a,b] → R 0 [b,c] → R 0 [a,c])) ∧
  (∀ e d c b a, ∃ y, R k [a,b,c,d,e,y]) ∧
  (∀ y z e d c b a, R k [a,b,c,d,e,y] → R k [a,b,c,d,e,z] → R 0 [y,z]) ∧
  (∀ e d c b a E D C B A, R 0 [a,A] → R 0 [b,B] → R 0 [c,C] → R 0 [d,D] →
    R 0 [e,E] → R k [a,b,c,d,e] → R k [A,B,C,D,E]) ∧
  (∀ y z e d c b a E D C B A, R 0 [a,A] → R 0 [b,B] → R 0 [c,C] → R 0 [d,D] →
    R 0 [e,E] → R 0 [y,z] → R k [a,b,c,d,e,y] → R k [A,B,C,D,E,z])

theorem holds_laws (R : Relations U) (x : U) (l : List U) (k : ℕ) :
    (laws k).holds R x l ↔ Laws R k := by
  simp only [laws,equivalence,all5,agree,Form.holds,holds_imp]
  exact Iff.rfl

def encode (M : Model) : Relations M.U
  | _, [a,b] => a = b
  | k, [a,b,c,d,e] => M.pred k a b c d e
  | k, [a,b,c,d,e,y] => y = M.fn k a b c d e
  | _, _ => False

theorem encode_represents (M : Model) : Represents (encode M) M id :=
  ⟨Function.surjective_id,fun _ _ => Iff.rfl,fun _ _ _ _ _ _ => Iff.rfl,
    fun _ _ _ _ _ _ _ => Iff.rfl⟩

theorem encode_laws (M : Model) (k : ℕ) : Laws (encode M) k := by
  simp only [Laws,encode]
  refine ⟨⟨fun _ => trivial,fun _ _ => Eq.symm,fun _ _ _ => Eq.trans⟩,
    fun _ _ _ _ _ => ⟨_,rfl⟩,fun _ _ _ _ _ _ _ a b => a.trans b.symm,?_,?_⟩
  · rintro e d c b a E D C B A rfl rfl rfl rfl rfl h
    exact h
  rintro y z e d c b a E D C B A rfl rfl rfl rfl rfl rfl h
  exact h

theorem finite (T : R5NewSyntax.Theory) (M : Model) (x : M.U) (d : ℕ)
    (h : ∀ i ≤ d, (T i).holds M x []) :
    ∃ U : Type, ∃ R : Relations U, ∃ y : U, ∀ i ≤ d, (translate T i).holds R y [] := by
  refine ⟨M.U,encode M,x,fun i hi => ?_⟩
  rw [translate,Form.holds,holds_laws]
  exact ⟨encode_laws M i, ((encode_represents M).formula x (T i) []).mp (h i hi)⟩

/-- 全部公理给出商域。函数值可由任一组代表上的图见证取得。 -/
theorem quotientModel (R : Relations U) (h : ∀ k, Laws R k) :
    ∃ M : Model, ∃ π : U → M.U, Represents R M π := by
  obtain ⟨refl,symm,trans⟩ := (h 0).1
  let S : Setoid U := ⟨fun a b => R 0 [a,b],refl,fun {_ _} => symm _ _,fun {_ _ _} => trans _ _ _⟩
  let π := Quotient.mk S
  let rep (x : U) := (π x).out
  have back (x : U) : R 0 [rep x,x] := Quotient.mk_out (s:=S) x
  have forth (x : U) : R 0 [x,rep x] := symm _ _ (back x)
  have eq (a b : U) : R 0 [a,b] ↔ π a = π b := by
    change S.r a b ↔ Quotient.mk S a = Quotient.mk S b
    exact ⟨fun hab => Quotient.sound hab,fun hab => Quotient.exact hab⟩
  let f (k : ℕ) (a b c d e : Quotient S) : U :=
    ((h k).2.1 e.out d.out c.out b.out a.out).choose
  let M : Model := {
    U := Quotient S
    fn := fun k a b c d e => π (f k a b c d e)
    pred := fun k a b c d e => R k [a.out,b.out,c.out,d.out,e.out] }
  refine ⟨M,π,Quotient.mk_surjective,eq,?_,?_⟩
  · intro k a b c d e
    have cp := (h k).2.2.2.1
    exact ⟨cp _ _ _ _ _ _ _ _ _ _ (forth a) (forth b) (forth c) (forth d) (forth e),
      cp _ _ _ _ _ _ _ _ _ _ (back a) (back b) (back c) (back d) (back e)⟩
  intro k a b c d e y
  let z := f k (π a) (π b) (π c) (π d) (π e)
  have hz : R k [rep a,rep b,rep c,rep d,rep e,z] :=
    ((h k).2.1 (rep e) (rep d) (rep c) (rep b) (rep a)).choose_spec
  have transfer (t : U) (ht : R 0 [z,t]) : R k [a,b,c,d,e,t] :=
    (h k).2.2.2.2 _ _ _ _ _ _ _ _ _ _ _ _ (back a) (back b) (back c) (back d) (back e) ht hz
  change R k [a,b,c,d,e,y] ↔ π y = π z
  rw [← eq]
  exact ⟨fun hy => (h k).2.2.1 y z e d c b a hy (transfer z (refl z)),
    fun hy => transfer y (symm _ _ hy)⟩

theorem decode (T : R5NewSyntax.Theory) {U : Type} (R : Relations U) (x : U)
    (h : ∀ i, (translate T i).holds R x []) :
    ∃ M : Model, ∃ π : U → M.U, Function.Surjective π ∧ (∀ i, (T i).holds M (π x) []) ∧
      ∀ (p : Sentence) (a : List U), p.holds M (π x) (a.map π) ↔ (compile p).holds R x a := by
  simp only [translate,Form.holds,holds_laws] at h
  obtain ⟨M,π,r⟩ := quotientModel R (fun i => (h i).1)
  exact ⟨M,π,r.onto,fun i => (r.formula x (T i) []).mpr (h i).2,r.formula x⟩

end R5NewGraph
