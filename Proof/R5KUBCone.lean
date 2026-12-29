import R5KUBHistory

/-! 从任一标准历史出发，只检查生成词的前缀与真实追加，不比较两棵森林。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace R5KUB
open R4Forest.Histories (value represented)
open R5UpperSeeds (follows next_extend next_genuine extend)
open Encodable OneY.PairPTO OneY.PairPTO.ACA Calibration R5KFullRoute Ordinal
open BTBMS BTBMS.Scan BTBMS.Closure R5AdmissibleDomain
open R5KFairOrdinary (ρ)
open scoped Classical

def parse (i : ℕ) := (decode (α := ℕ × List ℕ) i).getD (0,[])

def beyond (s j : ℕ) := (parse j).1 = (parse s).1 ∧
    (parse j).2.take (parse s).2.length = (parse s).2

def branchAt (s i j : ℕ) := Move i j ∧ beyond s j

theorem beyond_pr (s) : PrimrecPred (beyond s) := by
  have p : Primrec parse := Primrec.option_getD.comp Primrec.decode (Primrec.const (0,[]))
  exact (Primrec.eq.comp (Primrec.fst.comp p) (Primrec.const _)).and
    (Primrec.eq.comp (Primrec.list_take.comp (Primrec.const _) (Primrec.snd.comp p)) (Primrec.const _))

theorem branch_pr (s) : PrimrecRel (branchAt s) := move_pr.and ((beyond_pr s).comp Primrec.snd)

theorem forward {s i j} (a : beyond s j) (m : Move i j) : beyond s i := by
  have u : (parse s).2.length ≤ (parse j).2.length := by
    have l := congrArg List.length a.2
    rw [List.length_take] at l
    omega
  obtain ⟨n,rfl⟩ : ∃ n, i = encode ((parse j).1,(parse j).2 ++ [n]) := ⟨_,m.2.2⟩
  simp only [beyond,parse,encodek,Option.getD_some] at *
  exact ⟨a.1,(List.take_append_of_le_length u).trans a.2⟩

theorem fold {i : ℕ} {x : Forest} (v : value i = some x) :
    (parse i).2.foldlM paperOp (seed (parse i).1) = some x := by
  obtain ⟨⟨m,l⟩,h,e⟩ := Option.bind_eq_some_iff.mp v
  simpa only [parse,h,Option.getD_some] using e

theorem contraction {x y : Forest} (xv : IsStd x) {l : List ℕ}
    (h : l.foldlM paperOp x = some y) : y ≤ x := by
  induction l generalizing x with
  | nil => cases h; exact le_rfl
  | cons n ns ih =>
    obtain ⟨z,r,w⟩ := Option.bind_eq_some_iff.mp (show (paperOp x n).bind
      (fun t => ns.foldlM paperOp t) = _ from h)
    have ne : x ≠ Tree.empty := by
      rintro rfl; change none = some z at r; contradiction
    have p := std_inL xv
    have e := (expand_eq_paperOp ne p.1 p.2.1 n).trans r
    exact (ih (.expand n xv e) w).trans (expand_lt ne p.1 p.2.1 e).le

theorem branch_le {s i j} {p : BTBMS.Std} (v : value s = some p.val)
    (e : branchAt s i j) : localMove p i j := by
  obtain ⟨x,_,h,_,_⟩ := next_genuine e.1
  refine ⟨e.1,(weak_iff h (value_code p)).mpr ?_⟩
  have t := fold h
  have l : (parse j).2 = (parse s).2 ++ (parse j).2.drop (parse s).2.length := by
    exact (List.take_append_drop _ _).symm.trans (congrArg (· ++ _) e.2.2)
  rw [l,e.2.1,List.foldlM_append,fold v] at t
  exact contraction p.property (l:=(parse j).2.drop (parse s).2.length) t

theorem branch_min {s : ℕ} {p : BTBMS.Std} (v : value s = some p.val) (q : ℕ → O)
    (d : ∀ i j, branchAt s i j → q i < q j) : ρ p ≤ q s := by
  suffices ∀ a : O, ∀ i, place i = a → weak i i → beyond s i → a ≤ q i from
    this _ _ (place_eq v) ((weak_iff v v).mpr le_rfl) (by simp [beyond])
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro i e w f
    obtain ⟨x,_,u,_,_⟩ := w
    let X : BTBMS.Std := ⟨x,(represented _).mpr ⟨i,u⟩⟩
    refine le_of_forall_lt fun b l => ?_
    obtain ⟨j,m,t⟩ := next_level (x:=X) u (l.trans_eq (e.symm.trans (place_eq (x:=X) u)))
    have h := ih _ ((descent m).trans_eq e) _ rfl m.2.1 (forward f m)
    exact (t.trans h).trans_lt (d _ _ ⟨m,f⟩)

theorem branch_small {s : ℕ} {p : BTBMS.Std} (v : value s = some p.val) :
    Small (branchAt s) ↔ ρ p < κ := by
  constructor
  · rintro ⟨_,l,_,u,d⟩
    exact (branch_min v _ d).trans_lt ((u _).trans l)
  intro l
  obtain ⟨_,e,_,c,d⟩ := (local_small p).mpr l
  exact ⟨_,e,_,c,fun i j t => d i j (branch_le v t)⟩

end R5KUB
