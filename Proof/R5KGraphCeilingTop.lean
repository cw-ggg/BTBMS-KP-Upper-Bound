import R5KGraphCeilingBands
import R5KBandsAuditGraph

/-! 端点谱极限与原始末名以前的最后一个点。 -/
set_option autoImplicit false
noncomputable section
namespace R5KGraphCeiling
open Ordinal R5KFairCompile R5KLowerRestart R5KLowerGap
open R5KLowerRestart.FairRun (graph route X a b batches)
open R5KFairLevels (O)
open scoped Classical
variable {o : OrderD} {p v : D} {n : ℕ}

/-- 任何一条闭档边都不能从 Θ 以上跨到其严格前段。 -/
theorem reflectLimit (h : limit o ≤ Inc o v) (l : p < v) (e : Edge n p.val v.val) :
    limit o ≤ Inc o p := by
  letI := o
  apply Ordinal.iSup_le
  intro k
  obtain ⟨y,⟨x,xy,r⟩,t⟩ := atFloor o k
  have yv : y < v := (typein_lt_typein _).mp (t.trans_lt ((below o _).trans_le h))
  let S : Finset X := {p.val,x.val,y.val}
  have bnd : ∀ z ∈ S, z < v.val := by
    intro z m
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact l
    · exact xy.trans yv
    exact yv
  obtain ⟨f,u,w,_,g,_⟩ := batches e (between n).1 l S (by simp [S]) bnd {k}
  have mx : x.val ∈ S := by simp [S]
  have my : y.val ∈ S := by simp [S]
  have low : End k ⟨f y.val,(w _ my).trans p.property⟩ :=
    ⟨⟨f x.val,(w _ mx).trans p.property⟩,u mx my xy,g _ mx _ my _ (by simp) r⟩
  exact (floor_le low).trans ((typein_lt_typein ((· < ·) : D → D → Prop)).mpr (w _ my)).le

private theorem topPos (t : ℕ) : route.pos a t + 1 = route.pos b t := by
  have k := route.node_spec (s:=0) (a:=0) (by rw [route.start.width]; decide)
  induction t with
  | zero => rw [show route.pos a 0 = 0 from k.2]; rfl
  | succ t ih =>
    have hb := route.max_at t
    have lt := (route.step t).lt
    have bd := (route.step t).bound
    change route.pos b t + 1 = _ at hb
    rw [Route.next (show a.born ≤ t from k.1.trans (Nat.zero_le _)),Route.next (show b.born ≤ t from Nat.zero_le _)]
    unfold Turn.old QB.shift
    rw [if_pos (by omega),if_pos (by omega)]; omega

theorem last (p : D) : p ≤ graph.a := by
  have g : a.born ≤ 0 := (route.node_spec (s:=0) (a:=0) (by rw [route.start.width]; decide)).1
  have u := (Route.lt_at le_rfl (show b.born ≤ p.val.born from Nat.zero_le _)).mp p.property
  apply not_lt.mp
  intro l
  have t := (Route.lt_at (g.trans (Nat.zero_le _)) le_rfl).mp (show a < p.val from l)
  have k := topPos p.val.born
  omega

theorem mass_eq (o : OrderD) : R5KFullRoute.mass o = Order.succ (Inc o graph.a) := by
  letI := o
  refine le_antisymm (le_of_not_gt ?_) (Order.succ_le_iff.mpr (typein_lt_type _ _))
  intro l
  obtain ⟨x,t⟩ := typein_surj ((· < ·) : D → D → Prop) l
  exact (last x).not_gt ((typein_lt_typein _).mp ((Order.lt_succ _).trans_eq t.symm))

theorem cofinalFixed (o : OrderD) (v : D) (m : v < graph.a) :
    ∃ p : D, v < p ∧ p < graph.a ∧ limit o ≤ Inc o p ∧ omega0 ^ Inc o p = Inc o p := by
  obtain ⟨x,y,l,k,e,_,h,t,_⟩ := Graph.allocate batches graph.initial FairRun.before
    (between 3).2 (Route.weaken graph.initial (Price.rung_fits 3 0) (between 3).1 (between 3).2.le)
    {v.val} (by simpa using m) ∅
  let p : D := ⟨x,(l.trans k).trans FairRun.before⟩
  let z : D := ⟨y,k.trans FairRun.before⟩
  have u : limit o ≤ Inc o z := reflectLimit (upper o) k h
  refine ⟨p,t _ (Finset.mem_singleton_self _),l.trans k,reflectLimit u l e,?_⟩
  letI := o
  let w := R5KPriceRanks.Moving.make 1 1 ⟨p,l.trans k⟩ ⟨z,k⟩ e
  rw [← show _ = Inc o p from subrank o ⟨p,l.trans k⟩]
  exact w.fixed

theorem strict (o : OrderD) : limit o < Inc o graph.a := by
  letI := o
  obtain ⟨_,v,_,m,_⟩ := graph.pair 3
  obtain ⟨_,_,l,h,_⟩ := cofinalFixed o v m
  exact h.trans_lt ((typein_lt_typein _).mpr l)

theorem topFixed (o : OrderD) : omega0 ^ Inc o graph.a = Inc o graph.a := by
  letI := o
  have co (x : O) (l : x < Inc o graph.a) :
      ∃ z : O, x < z ∧ z < Inc o graph.a ∧ omega0 ^ z = z := by
    obtain ⟨v,e⟩ := typein_surj ((· < ·) : D → D → Prop) (l.trans (typein_lt_type _ _))
    obtain ⟨p,t,m,_,h⟩ := cofinalFixed o v ((typein_lt_typein _).mp (e.trans_lt l))
    exact ⟨_,e.symm.trans_lt ((typein_lt_typein _).mpr t),(typein_lt_typein _).mpr m,h⟩
  have u : Order.IsSuccLimit (Inc o graph.a) := by
    refine Ordinal.isSuccLimit_iff.mpr ⟨(bot_le.trans_lt (strict o)).ne',
      Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
    intro x l
    obtain ⟨_,t,m,_⟩ := co x l
    exact (Order.succ_le_iff.mpr t).trans_lt m
  have norm := isNormal_opow one_lt_omega0
  apply le_antisymm _ norm.strictMono.le_apply
  apply (norm.le_iff_forall_le u).mpr
  intro x l
  obtain ⟨_,t,m,h⟩ := co x l
  exact ((norm.strictMono t).trans_eq h).le.trans m.le

open OmegaY.PTO (omegaType)
open R5KFullRoute (mass ceiling)

theorem first (o : OrderD) : omegaType < floor o 0 := by
  letI := o
  obtain ⟨v,⟨p,l,e⟩,t⟩ := atFloor o 0
  exact (R5KBandsAudit.common o (x:=p) (y:=v) e).1.trans_lt
    (((typein_lt_typein _).mpr l).trans_eq t)

theorem power {x z : O} (h : x < z) (e : omega0 ^ z = z) : x ^ x < z := by
  have m := isPrincipal_mul_omega0_opow_opow z
  rw [e,e] at m
  refine (opow_le_opow_left x (isNormal_opow one_lt_omega0).strictMono.le_apply).trans_lt ?_
  rw [← opow_mul]
  exact ((isNormal_opow one_lt_omega0).strictMono (m h h)).trans_eq e

theorem gaps (o : OrderD) : omegaType ^ omegaType < limit o ∧
    limit o ^ limit o < Inc o graph.a ∧ mass o = Inc o graph.a + 1 ∧
    ceiling o = Inc o graph.a + omega0 := by
  refine ⟨power ((first o).trans (below o 0)) (fixed o),power (strict o) (topFixed o),
    mass_eq o,?_⟩
  rw [ceiling,mass_eq,show Order.succ (Inc o graph.a) = Inc o graph.a + 1 from rfl,add_assoc,
    one_add_omega0]

theorem noFiniteScript {Q P : OmegaY.PTO.Gap.Declared.Order} (h : limit o ≤ Q.otp)
    (same : P.rel = Q.rel) (S : Finset (R5KFullRoute.Row Q))
    (take : ∀ x : R5KFullRoute.Row Q, x ∉ S → R5KFullRoute.inside P x.val) :
    ¬graph.Script o P := by
  intro s
  have b (k : ℕ) : P.otp + k < limit o := by
    induction k with
    | zero => simpa using script s
    | succ k ih => rw [Nat.cast_succ,← add_assoc]; exact (lim o).succ_lt ih
  exact (b S.card).not_ge (h.trans (R5KFullRoute.remove same S take))

#print axioms mass_eq
#print axioms topFixed
#print axioms gaps
#print axioms noFiniteScript
end R5KGraphCeiling
