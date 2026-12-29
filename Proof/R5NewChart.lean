import R5NewSyntaxChart

/-! 任意站位表的单域解释。各纤维的元素连同其基点一起存入不交并。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5NewChart
open R5NewStation R5NewSyntax
open GapStudy.ThreeSort (Kind)

theorem low_inj : Function.Injective lowCode := by
  intro p q
  induction p generalizing q <;> cases q <;>
    (try casesm* Kind) <;>
    simp [lowCode, Nat.pair_eq_pair] <;> grind

theorem gate_inj : Function.Injective gateCode := by
  intro p q
  induction p generalizing q <;> cases q <;>
    (try casesm* Kind) <;>
    simp [gateCode, Nat.pair_eq_pair] <;> grind

theorem fn_inj : Function.Injective Fn.code := by
  intro p q
  cases p <;> cases q <;> simp [Fn.code, Nat.pair_eq_pair]

theorem pr_inj : Function.Injective Pr.code := by
  intro p q
  cases p <;> cases q <;> simp [Pr.code, Nat.pair_eq_pair, low_inj.eq_iff, gate_inj.eq_iff]

noncomputable section
open Classical

inductive Obj (D : Table) where
  | w (w : D.S.W)
  | n (n : D.N)
  | h (w v : D.S.W) (f : D.S.Hom w v)
  | r (w : D.S.W) (x : D.R.D w)
  | f (w : D.S.W) (y : D.F.D w)
  | a (w : D.S.W) (a : D.A.D w)
  | t (w : D.S.W) (t : D.T.D w)

variable (D : Table)

/-- 箭头和纤维元素自带基点。需对齐两个基点时，沿等式转移第二个输入。 -/
def op : Fn → Obj D → Obj D → Obj D → Obj D → Obj D → Obj D
  | .zero, _, _, _, _, _ => .n D.zero
  | .succ, .n n, _, _, _, _ => .n (D.succ n)
  | .unit, .w w, _, _, _, _ => .h w w (D.S.unit w)
  | .comp, _, _, _, .h w v f, .h b u g =>
    if e : b = v then .h w u (D.S.comp f (e ▸ g)) else .n D.zero
  | .mapR, _, _, .h w v f, .r b x, _ =>
    if e : b = w then .r v (D.R.map f (e ▸ x)) else .n D.zero
  | .mapF, _, _, .h w v f, .f b y, _ =>
    if e : b = w then .f v (D.F.map f (e ▸ y)) else .n D.zero
  | .mapA, _, _, .h w v f, .a b a, _ =>
    if e : b = w then .a v (D.A.map f (e ▸ a)) else .n D.zero
  | .mapT, _, _, .h w v f, .t b t, _ =>
    if e : b = w then .t v (D.T.map f (e ▸ t)) else .n D.zero
  | .readN i, _, .a _ a, _, _, _ => .n ((D.read a).n i)
  | .readR i, _, .a w a, _, _, _ => .r w ((D.read a).r i)
  | .readF i, _, .a w a, _, _, _ => .f w ((D.read a).c i)
  | .number, _, .a w a, .n n, _, _ => .a w (D.number a n)
  | .real, _, .a w a, .r b x, _, _ =>
    if e : b = w then .a w (D.real a (e ▸ x)) else .n D.zero
  | .fam, _, .a w a, .f b y, _, _ =>
    if e : b = w then .a w (D.fam a (e ▸ y)) else .n D.zero
  | .flag, .w w, _, _, _, _ => .r w (D.E w)
  | _, _, _, _, _, _ => .n D.zero

/-- 守卫取构造子的像，箭头与纤维守卫按给定基点取像。 -/
def test : Pr → Obj D → Obj D → Obj D → Obj D → Obj D → Prop
  | .isW, z, _, _, _, _ => ∃ w, Obj.w w = z
  | .isN, z, _, _, _, _ => ∃ n, Obj.n n = z
  | .isH, .w w, .w v, z, _, _ => ∃ f, Obj.h w v f = z
  | .isR, .w w, z, _, _, _ => ∃ x, Obj.r w x = z
  | .isF, .w w, z, _, _, _ => ∃ y, Obj.f w y = z
  | .isA, .w w, z, _, _, _ => ∃ a, Obj.a w a = z
  | .isT, .w w, z, _, _, _ => ∃ t, Obj.t w t = z
  | .rel i, .n n, .n j, _, _, _ => D.rel i n j
  | .chi, .n n, .n j, _, _, _ => D.χ n j
  | .pay i, .w w, _, _, _, _ => D.P i w
  | .mem, _, .n n, .r _ x, _, _ => D.m n x
  | .elem, _, .r w x, .f b y, _, _ => if e : b = w then D.u x (e ▸ y) else False
  | .mark i, _, .t w t, .a b a, _, _ => if e : b = w then D.O i t (e ▸ a) else False
  | .vote p, _, .t w t, .a b a, _, _ => if e : b = w then D.V p t (e ▸ a) else False
  | .authN l, _, .r w x, .a b a, _, _ => if e : b = w then D.AN l x (e ▸ a) else False
  | .authR k l, _, .f w y, .a b a, _, _ => if e : b = w then D.AR k l y (e ▸ a) else False
  | _, _, _, _, _, _ => False

def model : Model where
  U := Obj D
  fn := Function.extend Fn.code (op D) (fun _ _ _ _ _ _ => .n D.zero)
  pred := Function.extend Pr.code (test D) (fun _ _ _ _ _ _ => False)

def point : (model D).U := Obj.n D.zero

theorem model_op (f : Fn) : (model D).op f = op D f :=
  fn_inj.extend_apply (op D) (fun _ _ _ _ _ _ => .n D.zero) f

theorem model_test (p : Pr) : (model D).test p = test D p :=
  pr_inj.extend_apply (test D) (fun _ _ _ _ _ _ => False) p

def chart : Chart (model D) D where
  d := point D
  W := Obj.w
  injW := by intro x y e; cases e; rfl
  N := Obj.n
  injN := by intro x y e; cases e; rfl
  H := fun {w v} => Obj.h w v
  injH := by intro w v x y e; cases e; rfl
  R := fun {w} => Obj.r w
  injR := by intro w x y e; cases e; rfl
  F := fun {w} => Obj.f w
  injF := by intro w x y e; cases e; rfl
  A := fun {w} => Obj.a w
  injA := by intro w x y e; cases e; rfl
  T := fun {w} => Obj.t w
  injT := by intro w x y e; cases e; rfl
  zero := by rw [model_op]; rfl
  succ _ := by rw [model_op]; rfl
  unit _ := by rw [model_op]; rfl
  comp _ _ _ _ _ := by simp [model_op, op]; rfl
  mapR _ _ _ _ := by simp [model_op, op]; rfl
  mapF _ _ _ _ := by simp [model_op, op]; rfl
  mapA _ _ _ _ := by simp [model_op, op]; rfl
  mapT _ _ _ _ := by simp [model_op, op]; rfl
  readN _ _ _ := by rw [model_op]; rfl
  readR _ _ _ := by rw [model_op]; rfl
  readF _ _ _ := by rw [model_op]; rfl
  number _ _ _ := by rw [model_op]; rfl
  real _ _ _ := by simp [model_op, op]; rfl
  fam _ _ _ := by simp [model_op, op]; rfl
  flag _ := by rw [model_op]; rfl
  isW _ := by rw [model_test]; rfl
  isN _ := by rw [model_test]; rfl
  isH _ _ _ := by rw [model_test]; rfl
  isR _ _ := by rw [model_test]; rfl
  isF _ _ := by rw [model_test]; rfl
  isA _ _ := by rw [model_test]; rfl
  isT _ _ := by rw [model_test]; rfl
  rel _ _ _ := by rw [model_test]; rfl
  chi _ _ := by rw [model_test]; rfl
  pay _ _ := by rw [model_test]; rfl
  mem _ _ _ := by rw [model_test]; rfl
  elem _ _ _ := by simp [model_test, test]
  mark _ _ _ _ := by simp [model_test, test]
  vote _ _ _ _ := by simp [model_test, test]
  authN _ _ _ _ := by simp [model_test, test]
  authR _ _ _ _ _ := by simp [model_test, test]

theorem exists_chart : ∃ M : Model, Nonempty (Chart M D) :=
  ⟨model D, ⟨chart D⟩⟩

end
end R5NewChart
