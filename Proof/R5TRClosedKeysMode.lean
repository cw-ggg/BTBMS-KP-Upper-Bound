import R5TRClosedKeysLetters
import R5TRClosedListNative
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosedKeys
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRAlignment.Frame R5TRRegistration R5TRClock
open R5TRSplit (startAt total part)
open R5TRLastWord (trunk)
open R5UpperKernel (weakIndex weak_test)
open R4Validity (enc)
open TBMS.Native (Expr ExprLt)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {X : Type} {Γ : Ctx M X}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {m : ℕ} {path : R5TRClock.Path m G}
  (f : Frame path R)
open R5TRClosed (pr_norm physicalAddr record firstPool pool)
open R5TRSplit (owner root body piece count raw)
open TBMS.Native (Entry Column lexRun entryCmp columnCmp)
open R5TRLastWord (spliceRoot cutRoot)
open R5TRClosedList.Native (cols entries)
open R5TRClosed (lowerCol)
open R5TRSplit (lead)

def group (c : Column) : ℕ := if cut c = [] then 0 else if skip c = 1 then 1 else 2

theorem pr_group : Primrec group := Primrec.ite (Primrec.eq.comp pr_cut (Primrec.const []))
  (Primrec.const 0) (Primrec.ite (Primrec.eq.comp pr_skip (Primrec.const 1)) (Primrec.const 1) (Primrec.const 2))

namespace Native
open R5TRClosed (lowerSnoc lowerColSnoc)
local notation "lo" => R5TRClosed.lower
abbrev trim (u : ℕ) (e : Entry) := (e.1-u,lo u e.2)

theorem exposed (u v : ℕ) (c d : Column) (H J : Expr) (i j : ℕ) :
    ExprLt (lo u (spliceRoot c i H)) (lo v (spliceRoot d j J)) ↔
    (match lexRun (((c.entries.drop i).map (trim u)).map entryCmp) ((d.entries.drop j).map (trim v)) with
      | .eq => TBMS.Native.cmp (lo u H) (lo v J)
      | z => z) = Ordering.lt := by
  simp only [ExprLt,TBMS.Native.cmp,TBMS.Native.expr_comparators,cols,spliceRoot,
    TBMSY.Band.list_columns,List.map_cons,lexRun,columnCmp,TBMS.Native.column_comparators,
    entries,R5TRLastWord.entries]
  rfl

theorem positiveHeight {H : Expr} (h : H ≠ .nil) (u : ℕ) : TBMS.Native.cmp (lo u H) .nil = .gt := by
  cases H with
  | nil => contradiction
  | snoc H c =>
    rw [lowerSnoc,TBMS.Native.cmp,TBMS.Native.expr_comparators,Expr.columns,Expr.columns,List.map_append]
    cases (lo u H).columns.map columnCmp <;> rfl

theorem groups {u v : ℕ} {c d : Column} {H J : Expr}
    (h : 0 < lead c) (g : 0 < lead d) (a : lead c ≤ u) (b : lead d ≤ v)
    (l : ExprLt (lo u (spliceRoot c 0 H)) (lo v (spliceRoot d 0 J))) :
    group c < group d ∨ (group c = group d ∧
      (group c = 0 → ExprLt (lo u H) (lo v J)) ∧
      ExprLt (lo u (spliceRoot c (skip c) H)) (lo v (spliceRoot d (skip d) J))) := by
  rw [exposed] at l
  rw [exposed]
  unfold lead at h g a b
  obtain ⟨p,F,t,e⟩ : ∃ p F t, c.entries = (p,F)::t := by
    cases e : c.entries with
    | nil => rw [e] at h; contradiction
    | cons r t => exact ⟨_,_,_,rfl⟩
  obtain ⟨q,K,s,k⟩ : ∃ q K s, d.entries = (q,K)::s := by
    cases k : d.entries with
    | nil => rw [k] at g; contradiction
    | cons r s => exact ⟨_,_,_,rfl⟩
  rw [e] at a; rw [k] at b
  have A : p-u = 0 := Nat.sub_eq_zero_of_le a
  have B : q-v = 0 := Nat.sub_eq_zero_of_le b
  simp only [group,cut_drop,skip,e,k,List.head?_cons,Option.map_some,Option.some.injEq]
  by_cases z : F = .nil <;> by_cases w : K = .nil
  · subst F K
    simp only [e,k,List.drop_zero,List.map_cons,lexRun,entryCmp,trim,A,B,show compare (0 : ℕ) 0 = .eq from rfl,
      show lo u .nil = .nil from rfl,show lo v .nil = .nil from rfl,
      show TBMS.Native.cmp .nil .nil = .eq from rfl] at l
    cases t <;> cases s <;> simp [ExprLt,lexRun] at l ⊢ <;> exact l
  · left; cases t <;> simp [z,w]
  · subst K
    simp only [e,k,List.drop_zero,List.map_cons,lexRun,entryCmp,trim,A,B,show compare (0 : ℕ) 0 = .eq from rfl,
      show lo v .nil = .nil from rfl,positiveHeight z u] at l
    contradiction
  · right; simp only [if_neg z,if_neg w,List.drop_zero,List.cons_ne_nil,if_false,OfNat.ofNat_ne_zero,
      Nat.zero_ne_one,false_implies,true_and]
    simpa only [e,k,List.drop_zero] using l
end Native

section
variable {N : Type} [LinearOrder N] [Zero N] {P : ℕ → N → N → Prop} (B : RawModel P)
abbrev mode (c : N) := program pr_group B c
abbrev remnant (c H : N) := cutRoot B c (program pr_skip B c) H

def Rule (c d u v H J : N) := B.zero < program R5TRSplit.pr_lead B c →
  B.zero < program R5TRSplit.pr_lead B d → ¬ u < program R5TRSplit.pr_lead B c →
  ¬ v < program R5TRSplit.pr_lead B d →
  Before B (norm B u (cutRoot B c B.zero H)) (norm B v (cutRoot B d B.zero J)) →
  mode B c < mode B d ∨ (mode B c = mode B d ∧
    (mode B c = B.zero → Before B (norm B u H) (norm B v J)) ∧
    Before B (norm B u (remnant B c H)) (norm B v (remnant B d J)))
end

theorem rule (facts : Facts M) (c d u v H J : M.N) : Rule R c d u v H J := by
  have tr := transfer facts R (P:=fun B z =>
    let l := B.left z
    let r := B.right z
    Rule B (B.left l) (B.left r) (B.left (B.right l)) (B.left (B.right r))
      (B.right (B.right l)) (B.right (B.right r)))
    (by dsimp only; unfold Rule Before; track_pr) (by
      intro z
      unfold Rule Before norm mode remnant cutRoot
      track_std
      simp only [encode_injective.eq_iff]
      intro h g a b l
      exact Native.groups h g (not_lt.mp a) (not_lt.mp b) l)
    (R.pair (R.pair c (R.pair u H)) (R.pair d (R.pair v J)))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

theorem modeZero (facts : Facts M) (c : M.N) : mode R c = R.zero ↔ program pr_cut R c = R.zero := by
  apply transfer facts R (P:=fun B z => mode B z = B.zero ↔ program pr_cut B z = B.zero) _ _ c
  · exact Raw.PRPred.iff (by track_pr) (by track_pr)
  intro z
  unfold mode
  action_std
  have e (l : List Entry) : encode l = 0 ↔ l = [] := encode_injective.eq_iff (b:=[])
  rw [e]; unfold group; split_ifs <;> simp_all
end
end R5TRClosedKeys
