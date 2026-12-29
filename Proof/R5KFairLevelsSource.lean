import R5KFairLevelsInterval

/-! Every type in the interval actually occurs at a K source. The restriction
argument keeps one full relation code. It never identifies its nonstandard
domain with the external initial segment. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairLevels
open Ordinal OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin Reduct GapStudy.Separation
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open R5KLogic R4Logic
open R5KLowerRestart.FairRun (graph)
open R5KFairCompile (OrderD Levels)

/-- Restriction of a full provable relation to any declared recursive domain. -/
theorem shrink {P : Presentation} {Q : Declared.Order} {n : ℕ}
    (pr : Bare.proves (Bare.minus n) (Declared.ofFull P)) (same : Q.rel = indexOf P.index) :
    Bare.proves (Bare.minus n) Q := by
  apply (Bare.minus_iff _ _).mpr
  intro U V M localSupply
  obtain ⟨lin,ind⟩ := (Bare.minus_iff _ _).mp pr M localSupply
  let H := M.toHeadData
  letI : Nonempty U := ⟨H.omega⟩
  let W := Eliminate.relation H
  obtain ⟨K,g⟩ := Bare.named H
  letI : Nonempty (Num V) := g.frame.sorts.num
  have m : ModelOf paBase W (Reals V) := by
    unfold W
    rw [← Eliminate.tests_eq]
    exact g.frame.aca
  unfold Bare.Holds
  rw [same]
  refine ⟨{ irrefl := fun x => lin.irrefl ⟨x.val,trivial⟩
            trans := fun x y z => lin.trans ⟨x.val,trivial⟩ ⟨y.val,trivial⟩ ⟨z.val,trivial⟩
            trichotomous := fun x y a b => by
              have t :=
                lin.trichotomous ⟨x.val,trivial⟩ ⟨y.val,trivial⟩ a b
              exact Subtype.ext (congrArg (fun v => v.val) t) },?_⟩
  apply (Descent.restrict_iff m _ _).mp
  intro Y hY prog x
  exact ind Y hY (fun i _ ih => prog i fun j l => ih j trivial l.2.2) x trivial

/-- An actual code for a cut, with exactly the indicated order type. -/
theorem cut (P : Presentation) (i : ℕ) :
    ∃ Q : Declared.Order, Q.rel = indexOf P.index ∧ Q.otp = @typein _ P.lt P.wo i := by
  classical
  letI := P.wo
  have c := (Declared.decidable_of_presentation P).decide
  have a : ComputablePred (fun x => P.lt x i) :=
    Computable.computablePred (c.comp (Computable.id.pair (Computable.const i)))
  have b : ComputablePred (fun x : ℕ × ℕ => P.lt x.1 i) :=
    Computable.computablePred (a.decide.comp Computable.fst)
  obtain ⟨k,e⟩ := standard_names (fun x _ => P.lt x i) b.to_re
  have dm : Descent.inside standard (some k) = fun x => P.lt x i := by
    funext x; simp [Descent.inside,e]
  have edge : ComputablePred (fun z : ℕ × ℕ =>
      Descent.restrict standard (some k) (indexOf P.index) z.1 z.2) := by
    apply Computable.computablePred
    apply ((a.decide.comp Computable.fst).cond ((a.decide.comp Computable.snd).cond c
      (Computable.const false)) (Computable.const false)).of_eq
    intro z
    by_cases x : P.lt z.1 i <;> by_cases y : P.lt z.2 i <;>
      simp [Descent.restrict,dm,standard_order,x,y]
  have wo : IsWellOrder {x // Descent.inside standard (some k) x}
      (fun x y => standard (indexOf P.index) x.val y.val) := by
    rw [dm,standard_order]
    exact inferInstanceAs (IsWellOrder _ (Subrel P.lt (fun x => P.lt x i)))
  refine ⟨⟨some k,indexOf P.index,by rwa [dm],edge,wo⟩,rfl,?_⟩
  have agree (D : ℕ → Prop) (r : ℕ → ℕ → Prop) (h : D = fun x => P.lt x i) (g : r = P.lt)
      (w : IsWellOrder {x // D x} (fun x y => r x.val y.val)) :
      @type _ (fun x y : {x // D x} => r x.val y.val) w = typein P.lt i := by
    subst D r
    exact type_subrel P.lt i
  exact agree _ _ dm (standard_order P) wo

/-- One fixed full comparison program suffices for all cuts in this interval. -/
theorem host : ∃ P : Presentation, Bare.proves (Bare.minus 2) (Declared.ofFull P) ∧
    bound < P.otp := by
  have pos : (1 : O) ≤ seedRank 2 := by
    rw [← show Order.succ (0 : O) = 1 from zero_add _]
    exact Order.succ_le_iff.mpr (bot_le.trans_lt (seedRank_strict (by decide : 0 < 2)))
  have a := opow_le_opow_right omega0_pos pos
  rw [opow_one,seed_fixed (by decide : 0 < 1)] at a
  have b := opow_le_opow_right omega0_pos ((natCast_lt_omega0 5).le.trans a)
  rw [seed_fixed (by decide : 0 < 1)] at b
  have c := opow_le_opow_right omega0_pos b
  rw [seed_fixed (by decide : 0 < 1)] at c
  have high : bound < seedRank 3 := c.trans_lt (seedRank_strict (by decide : 2 < 3))
  have hn : 0 < 2 := by decide
  obtain ⟨m,lt⟩ : ∃ m, bound < (Bare.tree hn m).otp := by
    by_contra! no
    exact high.not_ge ((Bare.tree_lub hn).2 (by rintro _ ⟨m,rfl⟩; exact no m))
  obtain ⟨A,ns,e,l⟩ := Bare.fast hn m
  obtain ⟨P,_,pr,h⟩ := Bare.guarded ns (Bare.lift_padded hn m e (Bare.local_tree 1 m))
  exact ⟨P,pr,lt.trans_le (l.trans h)⟩

theorem sourceOfType {α : O} (h : α ≤ bound) :
    ∃ Q : Declared.Order, Q.otp = α ∧ Bare.proves Schema.KNamed Q := by
  obtain ⟨P,pr,l⟩ := host
  letI := P.wo
  obtain ⟨i,r⟩ := typein_surj P.lt (h.trans_lt l)
  obtain ⟨Q,e,g⟩ := cut P i
  exact ⟨Q,g.trans r,Schema.global_to_K (k := 1) (Bare.lift_proof (shrink pr e))⟩

theorem sourceInterval {α : O} (lo : omega0 ^ omega0 < α) (hi : α < bound) :
    ∃ (Q : Declared.Order) (F : Set Formula) (d : Tree F false true [goal Q]) (m : ℕ),
      Q.otp = α ∧ Bare.proves Schema.KNamed Q ∧ F.Finite ∧ F ⊆ Source.theory ∧
      2 ≤ m ∧ d.height+1 < m ∧ d.cuts < m ∧ (∀ n, ¬Levels Q n (fun _ => True)) ∧
      ∀ o : OrderD, graph.Script o Q := by
  obtain ⟨Q,e,p⟩ := sourceOfType hi.le
  obtain ⟨F,d,m,f,s,t,l,c⟩ := finite_budget (root_of_proof Q p)
  refine ⟨Q,F,d,m,e,p,f,s,t,l,c,?_,fun o => script o (e.trans_lt hi)⟩
  intro n part
  exact (lo.trans_eq e.symm).not_ge ((R5KFairCompile.bounded part).trans
    (opow_le_opow_right omega0_pos (natCast_lt_omega0 n).le))

#print axioms sourceInterval
end R5KFairLevels
