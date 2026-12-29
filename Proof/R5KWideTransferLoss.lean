import R5KWideTransferPrice

/-! 反例针对本目录的同母表函数。未列入支撑的实际费用不保证保留。 -/
set_option autoImplicit false
noncomputable section
namespace R5KWideTransfer
open R5KLowerRestart Route FairRun R5KFullRoute OmegaY.PTO.Gap Ordinal Price
variable {Q : Declared.Order} {S : Finset (Row Q)} {n : ℕ}

theorem cheap (z : X) (n : ℕ) : route.Cheaper (variableFee z) (bill (n+1)) := by
  refine ⟨0,fun t _ => ?_⟩
  apply lt_of_lt_of_le _ (R5KLowerGap.prices.monotone (show 1 ≤ n+1 by omega))
  change rename _ ticket.key < R5KLowerGap.J 1
  generalize route.pos z t = x
  change BTBMS.Tree.cmp BTBMS.keyLabelCmp _ _ = .lt
  rfl

theorem outside {z x y : X} (l : x < z) : ¬route.Edge x y (variableFee z) := by
  intro e
  obtain ⟨U,h,v⟩ := e.support
  let f : X → ℕ := fun a => if a = z then 1 else 0
  have a : variableFee z f ≤ variableFee z (fun _ => 0) := h _ _ fun w hw => by
    simp [f,((v _ hw).trans_lt l).ne]
  have b : variableFee z (fun _ => 0) ≤ variableFee z f := h _ _ fun _ _ => Nat.zero_le _
  have d := le_antisymm a b
  have g : f z = 1 := by simp [f]
  unfold variableFee at d
  rw [g] at d
  exact (show rename (fun _ => 1) ticket.key ≠ rename (fun _ => 0) ticket.key by decide +kernel) d

namespace Buffer
variable (b : Buffer S (n+1)) (c : Row Q) (hc : c ∈ S)

theorem loss :
    ∃ z : X, (b.turn c hc).read.slot c < z ∧ z < b.read.slot c ∧ b.copy c hc z = z ∧
      route.Edge (b.read.slot c) b.read.tip (variableFee z) ∧
      route.Cheaper (variableFee z) (bill (n+1)) ∧
      ∀ y, ¬route.Edge (b.copy c hc (b.read.slot c)) y (act (b.copy c hc) (variableFee z)) := by
  let v := (b.turn c hc).read
  let u := b.read.slot c
  have old : v.slot c < u := (v.last c hc).lt
  have ctrl := b.read.last c hc
  obtain ⟨f,r⟩ := batch fair ctrl [v.slot c,u] (by
    exact List.forall_mem_cons.mpr ⟨old.trans ctrl.lt,by simpa [u] using ctrl.lt⟩) [] (by simp) [] (by simp)
  let z := f u
  have low : v.slot c < z := (r.fixed _ List.mem_cons_self old).symm.trans_lt
    (r.mono _ List.mem_cons_self _ (by simp) old)
  have high : z < u := r.below _ (by simp)
  have fix : b.copy c hc z = z := by
    apply Function.extend_apply'
    rintro ⟨x,e⟩
    have a : b.read.slot x.val = z := e
    have p := (b.read.compare x.property hc).mp (a.trans_lt high)
    have q : v.slot x.val = z := (b.fixed c hc p).trans a
    exact ((v.inner x.val x.property c hc p).lt.trans low).ne q
  have legal : route.Legal u (variableFee z) := by
    apply legal_roll (fun _ => z) (p:=ticket) (n:=1)
    · exact .history example_history label_scope (by decide +kernel)
    · exact ticket_paid.2.choose_spec.2.2
    · intros; omega
    exact fun _ _ => high.le
  refine ⟨z,low,high,fix,ctrl.lower fair legal (cheap z n),cheap z n,fun y => ?_⟩
  rw [b.image c hc hc]
  change ¬route.Edge (v.slot c) y (variableFee (b.copy c hc z))
  rw [fix]; exact outside low
end Buffer

#print axioms Buffer.loss
end R5KWideTransfer
