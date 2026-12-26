import R5AdmissibleRoot
import OneYTruth.ACA.RawBridge
import OneYTruth.ACA.GuardStrict

/-! 用同一代码同时控制标准计算与任意内部输入。长度和逐位解码即使在非标准输入
出现重码，比较器仍按原数打破平局。检查器重新核对读出的头和所有相邻带证书的步。 -/
set_option autoImplicit false
namespace R5UpperKB.Machine
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OmegaY.PTO.Gap
open Raw (Func Pred PR PRPred)
open Geo R5AdmissibleRoot
open Nat.Partrec (Code)
open scoped Classical
noncomputable section

structure Prog (f : ℕ → ℕ) where
  code : Code
  ns : NoSearch code
  eval : ∀ x, code.eval x = Part.some (f x)

def build {f : ℕ → ℕ} (p : Primrec f) : Prog f :=
  let u := compile_primrec (Primrec.nat_iff.mp p)
  ⟨u.choose,u.choose_spec.1,u.choose_spec.2⟩

abbrev Test (P : ℕ → Prop) := Prog (fun x => if P x then 1 else 0)

def test {P : ℕ → Prop} (p : PrimrecPred P) : Test P :=
  build (Primrec.ite p (Primrec.const 1) (Primrec.const 0))

variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
variable {f : ℕ → ℕ} {P : ℕ → Prop}

def Prog.val (a : Prog f) : Func := fun r x => (r.total a.code a.ns x).choose

theorem Prog.pr (a : Prog f) : PR a.val := ⟨_,a.ns,fun r x => (r.total _ a.ns x).choose_spec⟩

theorem Prog.std (a : Prog f) (x : ℕ) : a.val RawModel.standardModel x = f x := by
  have e : a.val RawModel.standardModel x ∈ a.code.eval x :=
    (RawModel.standardModel.total _ a.ns x).choose_spec
  rwa [a.eval,Part.mem_some_iff] at e

theorem std_test (a : Test P) (x y : ℕ) : standard (indexOf a.code) x y ↔ P (Nat.pair x y) := by
  rw [Raw.standard_test_code,a.eval,Part.mem_some_iff]
  split <;> simp_all

def bounded (p : ℕ) := yes p.unpair.1.unpair.1 p.unpair.1.unpair.2.unpair.1
  p.unpair.1.unpair.2.unpair.2 p.unpair.2

def size (x : ℕ) := (R5AdmissibleRoot.read x).length

def symbol (p : ℕ) := (R5AdmissibleRoot.read p.unpair.1).getD p.unpair.2 0

structure Parts (c : Checker) where
  head : Test (accepts c)
  fuel : Test bounded
  node : Test (good c)
  length : Prog size
  word : Prog symbol

def parts (c : Checker) : Parts c where
  head := test (c.pr.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))
  fuel := test (by
    have a := Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)
    have b := Primrec.unpair.comp (Primrec.snd.comp a)
    exact pr_yes (Primrec.fst.comp a) (Primrec.fst.comp b) (Primrec.snd.comp b)
      (Primrec.snd.comp Primrec.unpair))
  node := test ((pr_valid c).comp (Primrec.ofNat (List ℕ)))
  length := build (Primrec.list_length.comp (Primrec.ofNat (List ℕ)))
  word := build ((Primrec.list_getD 0).comp ((Primrec.ofNat (List ℕ)).comp
    (Primrec.fst.comp Primrec.unpair)) (Primrec.snd.comp Primrec.unpair))

variable {c : Checker} (D : Parts c)

def Len : Func := D.length.val

def Dig (x i : α) := D.word.val R (R.pair x i)

def Pass (h : α) := W (indexOf D.head.code) (R.left h) (R.right h)

def Yes (e x y t : α) := W (indexOf D.fuel.code) (R.pair e (R.pair x y)) t

def Dom (h x t : α) :=
  R.left (R.right h) = R.zero ∨ ∃ d, d < R.left (R.right h) ∧
    R.left (R.right h) = R.S d ∧ Yes R D d x x t

def Cert (h x y t : α) := Dom R D h x (R.left t) ∧ Dom R D h y (R.left (R.right t)) ∧
  Yes R D (R.right (R.right h)) x y (R.right (R.right t))

def Guard (x : α) :=
  R.run D.node.code x R.one ∧
  (R.zero < Len D R x → Pass R D (Dig R D x R.zero)) ∧
  (R.S (R.S R.zero) < Len D R x → Cert R D (Dig R D x R.zero)
    (R.left (Dig R D x (R.S (R.S R.zero)))) (Dig R D x (R.S R.zero))
    (R.right (Dig R D x (R.S (R.S R.zero))))) ∧
  ∀ i, i < Len D R x → R.S (R.S (R.S i)) < Len D R x →
    Cert R D (Dig R D x R.zero) (R.left (Dig R D x (R.S (R.S (R.S i)))))
      (R.left (Dig R D x (R.S (R.S i)))) (R.right (Dig R D x (R.S (R.S (R.S i)))))

def Cmp := GuardKB.Lt (Guard R D) (Len D R) (Dig R D)

variable {a b e x y t : Func}

theorem pr_dig (p : PR a) (q : PR b) : PR (fun r z => Dig r D (a r z) (b r z)) :=
  D.word.pr.comp (p.pair q)

theorem pr_dom (p : PR a) (q : PR x) (u : PR t) :
    PRPred (fun r z => Dom r D (a r z) (x r z) (t r z)) := by
  have h := p.right.left
  have v := q.comp PR.id.left
  have j := ((PR.id.right.pair (v.pair v)).rel (u.comp PR.id.left) D.fuel.ns)
  refine ((h.eq PR.zero).or ((((h.comp PR.id.left).eq PR.id.right.succ).and j).exBound h)).of_iff ?_
  intro N l z W r i
  simp only [Dom,Yes,r.left_pair,r.right_pair]

theorem pr_certTest (p : PR a) (q : PR x) (v : PR y) (u : PR t) :
    PRPred (fun r z => Cert r D (a r z) (x r z) (y r z) (t r z)) :=
  (pr_dom D p q u.left).and ((pr_dom D p v u.right.left).and
    ((p.right.right.pair (q.pair v)).rel u.right.right D.fuel.ns))

theorem pr_guard : PRPred (fun r x => Guard r D x) := by
  have g : PRPred (fun r x => r.run D.node.code x r.one) := ⟨_,D.node.ns,fun _ _ => Iff.rfl⟩
  have m := D.length.pr
  have h := pr_dig D PR.id PR.zero
  have head := (PR.zero.lt m).imp (h.left.rel h.right D.head.ns)
  have z := pr_dig D PR.id.left PR.zero
  have i := PR.id.right.succ.succ
  have u := pr_dig D PR.id.left i
  have v := pr_dig D PR.id.left i.succ
  have chk := pr_certTest D z v.left u.left v.right
  have f := pr_dig D PR.id PR.zero.succ.succ
  have first := (PR.zero.succ.succ.lt m).imp (pr_certTest D h f.left
    (pr_dig D PR.id PR.zero.succ) f.right)
  have rest := ((i.succ.lt (m.comp PR.id.left)).imp chk).allBound m
  refine (g.and (head.and (first.and rest))).of_iff ?_
  intro N l z W r x
  simp only [Guard,Pass,Len,r.left_pair,r.right_pair]

theorem pr_agree (u : PR a) (v : PR b) (k : PR e) :
    PRPred (fun r z => ∀ i, i < e r z → Dig r D (a r z) i = Dig r D (b r z) i) := by
  refine (((pr_dig D (u.comp PR.id.left) PR.id.right).eq
    (pr_dig D (v.comp PR.id.left) PR.id.right)).allBound k).of_iff ?_
  intro N l z W r x
  simp only [r.left_pair,r.right_pair]

theorem pr_cmp : PRPred (fun r x => Cmp r D (r.left x) (r.right x)) := by
  have u := PR.id.left
  have v := PR.id.right
  have m := D.length.pr
  have a := u.left
  have b := u.right
  have s := (v.lt (m.comp b)).and ((pr_agree D a b v).and
    ((pr_dig D a v).lt (pr_dig D b v)))
  have diff := s.exBound (m.comp u)
  have tail := (pr_agree D u v (m.comp v)).and (((m.comp v).lt (m.comp u)).or
    (((m.comp u).eq (m.comp v)).and (u.lt v)))
  have p := (pr_guard D).pre u
  have q := (pr_guard D).pre v
  refine ((p.neg.and (q.or (u.lt v))).or (p.and (q.and (diff.or tail)))).of_iff ?_
  intro N l z W r x
  simp only [Cmp,GuardKB.Lt,Len,r.left_pair,r.right_pair]

theorem uniform : ∃ k : Code, NoSearch k ∧
    (∀ x y, k.eval (Nat.pair x y) = Part.some (if Cmp RawModel.standardModel D x y then 1 else 0)) ∧
    ∀ {β : Type} [LinearOrder β] [Zero β] {T : ℕ → β → β → Prop}
      (r : RawModel T), T (indexOf k) = Cmp r D := by
  obtain ⟨d,h,t⟩ := pr_cmp D
  have eq {β : Type} [LinearOrder β] [Zero β] {T : ℕ → β → β → Prop}
      (r : RawModel T) (x y : β) : r.run (Raw.bit d) (r.pair x y) r.one ↔ Cmp r D x y := by
    simp only [r.bit_iff d h,t,r.left_pair,r.right_pair]
  refine ⟨_,Raw.bit_noSearch h,?_,fun r => funext fun x => funext fun y =>
    propext ((r.test _ _ _).trans (eq r x y))⟩
  intro x y
  let r := RawModel.standardModel
  apply Part.eq_some_iff.mpr
  split
  · next e => exact (eq r _ _).mpr e
  · next e => exact (r.bit_output d h (r.pair x y)).resolve_right (mt (eq r x y).mp e)

theorem prog_fn (a : Prog f) : Fn R.M (a.val R) := by
  apply R.M.graph
  intro u v p q
  apply (R.run_def a.code p q).of_eq
  intro i
  exact (R.run_iff (show R.run a.code (u i) (a.val R (u i)) from
    (R.total _ a.ns _).choose_spec)).trans eq_comm

theorem dig_fn {u v : α → α} (p : Fn R.M u) (q : Fn R.M v) :
    Fn R.M (fun i => Dig R D (u i) (v i)) := by
  unfold Dig
  rw [R.p]
  exact (prog_fn R D.word).comp (p.pair q)

theorem linear : IsStrictTotalOrder α (Cmp R D) :=
  GuardKB.internal_strict (Raw.admissible R (pr_guard D))
    (prog_fn R D.length) (fun p q => dig_fn R D p q)

end
end R5UpperKB.Machine
