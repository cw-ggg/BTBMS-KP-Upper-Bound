import OneYTruth.ACA.UniformPR
import R5AdmissibleDomainTheory

/-! 原二类 Hilbert 语言的可计算编码，沿用 UniformPR 的 formulaCode。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5UpperChecker
open OneY.PairPTO.ACA.Second Encodable
noncomputable section

variable {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]

theorem lt (i j : ℕ) (h : 0 < i) : j < Nat.pair i j :=
  (Nat.right_le_pair 0 j).trans_lt (Nat.pair_lt_pair_left j h)

def tag (n : ℕ) := n.unpair.1
def val (n : ℕ) := n.unpair.2

theorem vlt {n : ℕ} (e : 0 < tag n) : val n < n := by
  simpa only [tag,val,Nat.pair_unpair] using lt (tag n) (val n) e

noncomputable def read (n : ℕ) : Formula :=
  if tag n = 0 then .eq (tag (val n)) (val (val n)) else
  if tag n = 1 then .rel (tag (val n)) (tag (val (val n))) (val (val (val n))) else
  if tag n = 2 then .mem (tag (val n)) (val (val n)) else
  if tag n = 3 then .neg (read (val n)) else
  if tag n = 4 then .and (read (tag (val n))) (read (val (val n))) else
  if tag n = 5 then .ex (tag (val n)) (read (val (val n))) else
  .exSet (tag (val n)) (read (val (val n)))
termination_by n
decreasing_by
  all_goals
    have h := vlt (n:=n) (by omega)
    first | exact h | exact (Nat.unpair_left_le _).trans_lt h | exact (Nat.unpair_right_le _).trans_lt h

theorem read_code (p : Formula) : read (formulaCode p) = p := by
  induction p <;> rw [read] <;> simp [formulaCode,tag,val, *]

theorem pr_tag : Primrec tag := Primrec.fst.comp Primrec.unpair
theorem pr_val : Primrec val := Primrec.snd.comp Primrec.unpair

theorem pr_get {f : A → List B} {n : A → ℕ} (d : B) (h : Primrec f) (k : Primrec n) :
    Primrec (fun a => (f a).getD (n a) d) := (Primrec.list_getD d).comp h k

macro "pr_base" : tactic => `(tactic| with_reducible_and_instances first
  | exact Primrec.id | exact Primrec.fst | exact Primrec.snd | exact Primrec.const _
  | apply Primrec.fst.comp | apply Primrec.snd.comp | apply Primrec.pair
  | apply Primrec.ite | apply Primrec.eq.comp | apply Primrec.nat_lt.comp
  | apply PrimrecPred.and | apply PrimrecPred.or | apply PrimrecPred.not
  | apply pr_tag.comp | apply pr_val.comp | apply Primrec₂.natPair.comp
  | apply Primrec.nat_add.comp | apply Primrec.nat_sub.comp | apply Primrec.nat_mul.comp
  | apply Primrec.nat_max.comp | apply Primrec.list_cons.comp | apply pr_get
  | apply Primrec.option_some.comp)

def normStep (n : ℕ) (l : List ℕ) :=
  if tag n = 0 then Nat.pair 0 (val n) else
  if tag n = 1 then Nat.pair 1 (val n) else
  if tag n = 2 then Nat.pair 2 (val n) else
  if tag n = 3 then Nat.pair 3 (l.getD (val n) 0) else
  if tag n = 4 then Nat.pair 4 (Nat.pair (l.getD (tag (val n)) 0) (l.getD (val (val n)) 0)) else
  if tag n = 5 then Nat.pair 5 (Nat.pair (tag (val n)) (l.getD (val (val n)) 0)) else
  Nat.pair 6 (Nat.pair (tag (val n)) (l.getD (val (val n)) 0))

theorem pr_norm : Primrec (fun n => formulaCode (read n)) := by
  have step : Primrec₂ normStep := by
    apply Primrec₂.mk
    unfold normStep
    repeat' pr_base
  have h : Primrec₂ (fun (_ : ℕ) n => formulaCode (read n)) := by
    apply Primrec.nat_strong_rec _ (g := fun _ l => some (normStep l.length l))
    · exact .mk (Primrec.option_some.comp (step.comp (Primrec.list_length.comp Primrec.snd) Primrec.snd))
    intro _ n
    simp only [List.length_map,List.length_range]
    have pair (k : ℕ) : Nat.pair (tag k) (val k) = k := Nat.pair_unpair _
    have get (i : ℕ) (l : i < n) :
        ((List.range n).map (fun k => formulaCode (read k))).getD i 0 = formulaCode (read i) := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range l]; rfl
    conv_rhs => rw [read]
    unfold normStep
    split_ifs <;> simp only [formulaCode,pair]
    all_goals
      have a := vlt (n:=n) (by omega)
      simp only [get _ a,get (tag (val n)) ((Nat.unpair_left_le _).trans_lt a),get (val (val n)) ((Nat.unpair_right_le _).trans_lt a)]
  exact h.comp (Primrec.const 0) Primrec.id

scoped instance coded : Primcodable Formula where
  encode := formulaCode
  decode n := some (read n)
  encodek p := congrArg some (read_code p)
  prim := Primrec.nat_iff.mp (Primrec.succ.comp pr_norm)

theorem pr_read : Primrec read := Primrec.encode_iff.mp pr_norm

theorem pr_code : Primrec formulaCode := Primrec.encode

theorem pr_eq {x y : A → ℕ} (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun a => Formula.eq (x a) (y a)) :=
  Primrec.encode_iff.mp (Primrec₂.natPair.comp (Primrec.const 0) (Primrec₂.natPair.comp hx hy))

theorem pr_rel {r x y : A → ℕ} (hr : Primrec r) (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun a => Formula.rel (r a) (x a) (y a)) :=
  Primrec.encode_iff.mp (Primrec₂.natPair.comp (Primrec.const 1)
    (Primrec₂.natPair.comp hr (Primrec₂.natPair.comp hx hy)))

theorem pr_mem {x y : A → ℕ} (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun a => Formula.mem (x a) (y a)) :=
  Primrec.encode_iff.mp (Primrec₂.natPair.comp (Primrec.const 2) (Primrec₂.natPair.comp hx hy))

variable {p q : A → Formula} {i : A → ℕ}
theorem pr_neg (h : Primrec p) : Primrec (fun a => (p a).neg) :=
  Primrec.encode_iff.mp (Primrec₂.natPair.comp (Primrec.const 3) (pr_code.comp h))
theorem pr_and (h : Primrec p) (k : Primrec q) : Primrec (fun a => (p a).and (q a)) :=
  Primrec.encode_iff.mp (Primrec₂.natPair.comp (Primrec.const 4)
    (Primrec₂.natPair.comp (pr_code.comp h) (pr_code.comp k)))
theorem pr_ex (h : Primrec i) (k : Primrec p) : Primrec (fun a => Formula.ex (i a) (p a)) :=
  Primrec.encode_iff.mp (Primrec₂.natPair.comp (Primrec.const 5) (Primrec₂.natPair.comp h (pr_code.comp k)))
theorem pr_exSet (h : Primrec i) (k : Primrec p) : Primrec (fun a => Formula.exSet (i a) (p a)) :=
  Primrec.encode_iff.mp (Primrec₂.natPair.comp (Primrec.const 6) (Primrec₂.natPair.comp h (pr_code.comp k)))

macro "pr_f" : tactic => `(tactic| with_reducible_and_instances first
  | pr_base | apply pr_code.comp | apply pr_read.comp
  | apply pr_eq | apply pr_rel | apply pr_mem | apply pr_neg | apply pr_and | apply pr_ex | apply pr_exSet)

end
end R5UpperChecker
