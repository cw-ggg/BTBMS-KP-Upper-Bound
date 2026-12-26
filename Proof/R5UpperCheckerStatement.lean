import R5UpperCheckerCompile

/-! 编译实数递归、公理模式和开放末句的全部参数守卫。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5UpperChecker
open OneY.PairPTO.ACA.Second GapStudy GapStudy.ThreeSort
noncomputable section

def nextGuard (d : ℕ) (v : ℕ × Formula) :=
  let s := Tagged.freeSlots d
  Formula.and v.2 (.and (Tagged.tag 0 (s.n v.1))
    (.and (Tagged.tag 1 (s.r v.1)) (Tagged.tag 2 (s.f v.1))))

theorem pr_guards : Primrec₂ (fun d n => Tagged.guards (Tagged.freeSlots d) n) := by
  have g : Primrec₂ nextGuard := by
    apply Primrec₂.mk
    simp only [nextGuard,Tagged.freeSlots,Tagged.tag]
    repeat' prc
  apply (Primrec.nat_rec (Primrec.const (Formula.eq 0 0)) g).of_eq
  intro d n
  induction n with
  | zero => rfl
  | succ n ih => simp only [ih]; rfl

variable {A : Type} [Primcodable A] {p : A → Full}

theorem statement_pr (hp : Primrec (fun a => emit (p a))) :
    Primrec (fun a => Tagged.statement (p a)) := by
  have d := pr_height.comp hp
  have g := pr_guards.comp d (pr_span.comp hp)
  have t := pr_trans.comp ((d.pair (Primrec.const ([],[],[]))).pair hp)
  refine (pr_neg (pr_and g (pr_neg t))).of_eq fun a => ?_
  change Formula.imp _ (trans (emit (p a)) (start (height (emit (p a))))) = _
  simp only [trans_emit,init_slots,height_emit,span_emit,Tagged.statement]

theorem pr_imp {f g : A → Formula} (a : Primrec f) (b : Primrec g) :
    Primrec (fun x => (f x).imp (g x)) := pr_neg (pr_and a (pr_neg b))

theorem ca_pr (k : Kind) (hp : Primrec (fun a => emit (p a))) :
    Primrec (fun a => Tagged.ca k (p a)) := by
  have d := pr_height.comp hp
  have h := Primrec.nat_add.comp d (Primrec.const 1)
  have j := Primrec.nat_add.comp d (Primrec.const 2)
  have g := pr_guards.comp h (pr_span.comp hp)
  have u := push_pr (s:=fun a => start (height (emit (p a))+1))
    (h.pair (Primrec.const ([],[],[]))) (Primrec.const (Tagged.KindIndex k)) j
  have t := pr_trans.comp (u.pair hp)
  have r := pr_rel (Primrec.const (3+Tagged.KindIndex k)) j (Primrec.const 0)
  have b := all_pr (Primrec.const (Tagged.KindIndex k)) j (pr_and (pr_imp r t) (pr_imp t r))
  refine (pr_imp g (pr_ex (Primrec.const 0) (pr_and
    (Primrec.const (Tagged.tag (Tagged.KindIndex k + 1) 0)) b))).of_eq fun a => ?_
  simp only [trans_emit,push_slots,init_slots,height_emit,span_emit,Tagged.ca,Tagged.body,Tagged.both]

theorem pr_clock_statement : Primrec (fun p => Tagged.statement (RealClock.Syntax.axiomFor (low p))) :=
  statement_pr pr_clock

theorem pr_ca (k : Kind) : Primrec (fun p => Tagged.ca k (.low (low p))) := ca_pr k pr_low

end
end R5UpperChecker
