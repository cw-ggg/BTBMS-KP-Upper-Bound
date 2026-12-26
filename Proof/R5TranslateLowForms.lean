import R5TranslateLowOrigin
import R5TranslateRecBranch
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5TranslateLow
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5UpperChecker R5UpperKB.Machine
open R5UpperTranslation R5TranslateVerified Encodable Denumerable
open Raw (PR PRPred Func)
open GapStudy GapStudy.ThreeSort
noncomputable section
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
local notation "M" => RawModel.standardModel
variable {a b c d f g : Func}

def Addresses (d n : α) := Address R d n ∧ ∀ i, i < n →
  let x := first R d i
  dest R 0 (init R d) i = x ∧ dest R 1 (init R d) i = R.S x ∧
    dest R 2 (init R d) i = R.S (R.S x) ∧ R.S d < x

theorem pr_addresses (h : PR a) (n : PR b) : PRPred (fun r z => Addresses r (a r z) (b r z)) := by
  have t := h.comp PR.id.left
  have e := beginP.pr.comp t
  have x := (destP false).pr.comp ((initP.pr.comp t).pair PR.id.right)
  have u (j) := pr_dest j e PR.id.right
  have w := ((u 0).eq x).and (((u 1).eq x.succ).and (((u 2).eq x.succ.succ).and (t.succ.lt x)))
  refine ((pr_address h n).and (w.allBound n)).of_iff ?_
  intro N l z W r i
  simp only [Addresses,first,dst,startAt,init,r.left_pair,r.right_pair]

theorem addresses_std (d n : ℕ) : Addresses M d n := by
  refine ⟨address_std _ _,?_⟩
  intro i _
  simp only [first_std,init_std,dest_std,T.succ_std]
  simp [slotAt,start,addr]; omega

def cover (d p : α) := Addresses R d (width R p) ∧ Guards R d (width R p)

theorem pr_cover (x : PR a) (p : PR b) : PRPred (fun r z => cover r (a r z) (b r z)) :=
  (pr_addresses x (spanP.pr.comp p)).and (pr_guards' x (spanP.pr.comp p))

def ca (j : ℕ) (v z : α) := ex R 5 R.zero (Con R (Rel R (num R (j+1)) R.zero R.zero)
  (allAt R j v (both R (Rel R (num R (3+j)) v R.zero) z)))

def CA (k : Kind) (b f : α) :=
  let j := Tagged.KindIndex k
  let p := moved R false R.zero b
  let d := R.S (dep R p)
  let v := R.S d
  let e := init R d
  let t := bind R j e v
  Trace R false b ∧ cover R d p ∧ Update R j (width R p) e v ∧ Checked R t p ∧
    f = imp R (ga R d (width R p)) (ca R j v (code R t p))

theorem pr_CA (k : Kind) (h : PR a) (y : PR b) : PRPred (fun r z => CA r k (a r z) (b r z)) := by
  let j := Tagged.KindIndex k
  have p := pr_moved false PR.zero h
  have d := (heightP.pr.comp p).succ
  have w := spanP.pr.comp p
  have e := beginP.pr.comp d
  have v := d.succ
  have t := pr_bind j e v
  have r := pr_rel' (pr_num (3+j)) v PR.zero
  have u := pr_allAt j v (pr_both r (pr_code' t p))
  have i := pr_rel' (pr_num (j+1)) PR.zero PR.zero
  have g := guardP.pr.comp (d.pair w)
  have c := R5UpperTranslation.pr_ex 5 PR.zero (pr_con i u)
  exact (pr_trace false h).and ((pr_cover d p).and ((pr_update j w e v).and
    ((pr_checked t p).and (y.eq (R5UpperTranslation.pr_imp g c)))))

theorem ca_std (k : Kind) (b f : Formula) :
    CA M k (formulaCode b) (formulaCode f) ↔ f = Tagged.ca k (.low (low b)) := by
  have hk : Tagged.KindIndex k ≤ 2 := by cases k <;> decide
  have z := update_std (Tagged.KindIndex k) hk
  simp only [CA,moved_std,show (M).zero=0 from rfl,change,Bool.false_eq_true,↓reduceIte,dep_std,
    T.succ_std,init_std,bind_std,cover,width_std,ga_std,trace_std,addresses_std,guards_std,z,
    checked_std,code_std,true_and,height_put,span_put,trans_put,push_slots,init_slots]
  rw [← formulaCode_injective.eq_iff (a:=f)]
  simp only [ca,allAt,both,R5TranslateVerified.Rel,Con,gen,ex,imp,neg,T.pair_std,num_std,
    Tagged.ca,Tagged.body,Tagged.depth,Tagged.width,Tagged.code,Tagged.both,Tagged.sortedAll,
    Formula.all,Formula.imp,Tagged.tag,formulaCode]
  rfl

open RealClock.Syntax (clock cut edge)

def topEx (x : T) := T.nt (T.someS (.lit 1) (T.nt x))

def shell : T :=
  let tagG := T.fixed (put GapNext.Weak.Syntax.tagGuard)
  let c := T.fixed (emit clock)
  let pair := T.fixed (put (edge 1 1 0))
  let line := T.someS (.lit 0) (T.both pair .arg)
  let hist := topEx (T.conj (T.fixed (put cut)) line)
  let gate := T.fixed (put (.elem 0 1))
  let solve := topEx (T.someS (.lit 0) (T.arr gate hist))
  T.arr (T.conj tagG c) solve

theorem shell_std (b : Formula) : T.eval M shell (moved M true (M).zero (formulaCode b)) =
    formulaCode (emit (RealClock.Syntax.axiomFor (low b))) := by
  have h : up 0 = (· + 2) := by funext i; simp [up]
  simp only [shell,topEx,T.arr,T.conj,T.someS,T.nt,T.both,T.eval,T.fixed_std,T.pair_std,
    num_std,moved_std,change,↓reduceIte,show (M).zero=0 from rfl,h]
  rfl

def Clock (b f : α) :=
  let p := T.eval R shell (moved R true R.zero b)
  let d := dep R p
  let e := init R d
  Trace R true b ∧ cover R d p ∧ Checked R e p ∧
    f = imp R (ga R d (width R p)) (code R e p) ∧ f = R5TranslateRec.clockProg.val R b

theorem pr_clock' (h : PR a) (y : PR b) : PRPred (fun r z => Clock r (a r z) (b r z)) := by
  have p := shell.pr.comp (pr_moved true PR.zero h)
  have d := heightP.pr.comp p
  have e := beginP.pr.comp d
  have g := guardP.pr.comp (d.pair (spanP.pr.comp p))
  exact (pr_trace true h).and ((pr_cover d p).and ((pr_checked e p).and
    ((y.eq (R5UpperTranslation.pr_imp g (pr_code' e p))).and (y.eq (R5TranslateRec.clockProg.pr.comp h)))))

theorem clock_std (b f : Formula) : Clock M (formulaCode b) (formulaCode f) ↔
    f = Tagged.statement (RealClock.Syntax.axiomFor (low b)) := by
  have h : R5TranslateRec.clockProg.val M (formulaCode b) = formulaCode (R5TranslateRec.statement b) := by rw [Prog.std,read_code]
  simp only [Clock,shell_std,trace_std,cover,addresses_std,guards_std,dep_std,init_std,
    checked_std,ga_std,width_std,code_std,trans_emit,init_slots,height_emit,span_emit,
    imp_std,Tagged.statement,true_and]
  rw [h,R5TranslateRec.statement,Tagged.statement,and_self]
  exact formulaCode_injective.eq_iff
end
end R5TranslateLow
