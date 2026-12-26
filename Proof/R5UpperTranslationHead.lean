import R5UpperTranslationRows

/-! 一个头程序同时运行原检验、行重编码和局部规则核验。 -/
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace R5UpperTranslation
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5UpperChecker R5UpperKB.Machine Encodable
open Raw (PR PRPred Func)
open R5AdmissibleRoot (accepts)
open scoped Classical
noncomputable section
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
local notation "M" => RawModel.standardModel

def Check (h : α) :=
  Run R (parts checker).head h ∧
  cells R h R.zero = R.zero ∧
  cells R h (top R h) = R.right (R.left h) ∧
  slot R h (top R h) = R.pair (lastProg.val R (R.right h)) (R.left (R.left h)) ∧
  (∀ i, i < top R h → cells R h (R.S i) = R.S (R.pair (slot R h i) (cells R h i))) ∧
  ∀ i, i < R.S (top R h) → Row R h i (slot R h i)

theorem pr_check : PRPred Check := by
  have t := countProg.pr
  have h := PR.id.left
  have i := PR.id.right
  have a := pr_slot h i
  have c := (pr_cells h i.succ).eq (a.pair (pr_cells h i)).succ
  have u := (pr_slot PR.id t).eq ((lastProg.pr.comp PR.id.right).pair h.left)
  have d := (pr_cells PR.id PR.zero).eq PR.zero
  have b := (pr_cells PR.id t).eq h.right
  have e := (pr_row h i a).allBound t.succ
  refine ((pr_run (parts checker).head PR.id).and
    (d.and (b.and (u.and ((c.allBound t).and e))))).of_iff ?_
  intro N l z W r j
  simp only [Check,top,r.left_pair,r.right_pair]

theorem top_std (h : ℕ) : top M h = (payload (tag h)).2.length := countProg.std h

theorem allRows_std (h : ℕ) : allRows h = (payload (tag h)).2.reverse ++
    [(last (val h),(payload (tag h)).1)] := (allRows_eq h).trans List.reverse_cons

theorem length_std (h : ℕ) : (allRows h).length = (top M h).succ := by
  simp only [allRows_std,List.length_append,List.length_reverse,List.length_singleton,top_std]

theorem payload_eq (h : ℕ) (a : accepts checker h) :
    Nat.pair (encode (payload (tag h)).1) (encode (payload (tag h)).2) = tag h := by
  rw [← encode_prod_val,Prod.mk.eta]; exact a.1

theorem cells_top (h : ℕ) (a : accepts checker h) :
    cells M h (top M h) = (M).right ((M).left h) := by
  have t := payload_eq h a
  have len : top M h = (payload (tag h)).2.reverse.length := by rw [top_std,List.length_reverse]
  · rw [cells_std,allRows_std,len,List.take_append_of_le_length le_rfl,List.take_length,
      List.reverse_reverse,proj₂,proj₁]
    simpa only [val,Nat.unpair_pair] using congrArg val t

theorem slot_top (h : ℕ) (a : accepts checker h) :
    slot M h (top M h) = (M).pair (lastProg.val M ((M).right h)) ((M).left ((M).left h)) := by
  have t := payload_eq h a
  have len : top M h = (payload (tag h)).2.reverse.length := by rw [top_std,List.length_reverse]
  · rw [slot_std,allRows_std,len,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self,
      proj₂,proj₁,proj₁,lastProg.std]
    have a1 : tag (tag h) = encode (payload (tag h)).1 := by
      simpa only [tag,Nat.unpair_pair] using congrArg tag t.symm
    have pair (p : Formula) (a : Aux) : encode ([(p,a)].getD 0 blank) =
        (M).pair (formulaCode p) (encode a) := rfl
    rw [a1,pair]

theorem cells_step (h : ℕ) : ∀ i, i < top M h →
    cells M h ((M).S i) = (M).S ((M).pair (slot M h i) (cells M h i)) := by
  · intro i s
    have e : i < (allRows h).length := by rw [length_std]; exact Nat.lt_succ_of_lt s
    change cells M h (i+1) = Nat.succ (Nat.pair (slot M h i) (cells M h i))
    rw [cells_std,slot_std,cells_std,List.take_succ_eq_append_getElem e,List.reverse_append,
      List.getD_eq_getElem _ _ e,List.reverse_singleton,List.singleton_append,encode_list_cons]

theorem checked_all (h : ℕ) (a : accepts checker h) : Checked (allRows h).reverse := by
  rw [allRows_eq,List.reverse_reverse]
  change verify (tag h) (val h) at a
  exact a.2

theorem read_step (l : Rows) (a : Checked l.reverse) (i : ℕ) (e : i < l.length) :
    Step (seen (l.take i).reverse) (l.getD i blank).2 (l.getD i blank).1 := by
  have t : i < l.reverse.reverse.length := by rw [List.reverse_reverse]; exact e
  have b := ordered a t
  rwa [List.reverse_reverse] at b

theorem row_index (h i : ℕ) (a : Checked (allRows h).reverse) (e : i < (allRows h).length) :
    Row M h i (slot M h i) := by
  rw [slot_std]
  generalize t : allRows h = l at *
  exact row_std t (Nat.le_of_lt e) (l.getD i blank) (read_step l a i e)

theorem row_step (h : ℕ) (a : accepts checker h) :
    ∀ i, i < (M).S (top M h) → Row M h i (slot M h i) := by
  intro i s
  refine row_index h i (checked_all h a) ?_
  rw [length_std]; exact s

theorem check_std (h : ℕ) : Check M h ↔ accepts checker h := by
  constructor
  · exact fun a => (run_std _ _).mp a.1
  intro a
  refine ⟨(run_std _ _).mpr a,?_,cells_top h a,slot_top h a,cells_step h,row_step h a⟩
  rw [cells_std]; rfl

theorem compile : ∃ d : Test (accepts checker),
    ∀ {β : Type} [LinearOrder β] [Zero β] {T : ℕ → β → β → Prop}
      (r : RawModel T) (z : β), Run r d z ↔ Check r z := by
  obtain ⟨c,n,e⟩ := pr_check
  have b {β : Type} [LinearOrder β] [Zero β] {T : ℕ → β → β → Prop}
      (r : RawModel T) (z : β) : r.run (Raw.bit c) z r.one ↔ Check r z :=
    (r.bit_iff c n z).trans (e r z)
  refine ⟨⟨_,Raw.bit_noSearch n,?_⟩,b⟩
  intro z
  apply Part.eq_some_iff.mpr
  split
  · next h => exact (b M _).mpr ((check_std _).mpr h)
  · next h => exact ((M).bit_output c n z).resolve_right (mt ((b M _).trans (check_std _)).mp h)

def D : Parts checker := {parts checker with head := compile.choose}

theorem pass (h : α) : Pass R D h ↔ Check R h := by
  rw [Pass,R.test,R.pair_unpair]
  exact compile.choose_spec R h

theorem synchronize (h : ℕ) : Pass M D h ↔ checker.verify (tag h) (val h) :=
  (pass M h).trans (check_std h)

theorem Syntax.root {x p : α} (v : Syntax R x p) : Inspect R x p :=
  v.2 p (by rw [R.s]; exact R.M.lt_next _) v.1

theorem Syntax.child {x p b : α} (v : Syntax R x p) (e : Child R p b) : Syntax R x b := by
  refine ⟨e.2,fun k a => v.2 k ?_⟩
  rw [R.s] at a ⊢
  exact a.trans_le (((R.M.next _ _).mpr e.1).trans (R.M.lt_next p).le)

theorem Check.last {h : α} (a : Check R h) :
    stmt R h (top R h) = lastProg.val R (R.right h) := by
  rw [stmt,a.2.2.2.1,R.left_pair]

theorem Check.step {h i : α} (a : Check R h) (e : i < R.S (top R h)) :
    Row R h i (slot R h i) := a.2.2.2.2.2 i e

end
end R5UpperTranslation
