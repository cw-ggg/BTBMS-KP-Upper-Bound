import R5BhoPtoSentence
import R5KClosureLaws

/-! 取 K 闭包程序的第零层。每一次都在同一扩张的真算术辅助模型
中从给定程序的归纳取得该层的归纳，不要求模型内部对层数全称化。 -/
set_option autoImplicit false
namespace R5BhoPto
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Second Geo Transfer Raw
open R5KClosure Ordinal
open scoped Ordinal
noncomputable section
variable (B : Presentation) {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}
  {Γ : Set Formula}

theorem tree_pr : PrimrecRel (tree (edge B 0)) := by
  have x := Primrec₂.natPair.comp (Primrec.const 0) (Primrec.fst (α:=ℕ) (β:=ℕ))
  have y := Primrec₂.natPair.comp (Primrec.const 0) (Primrec.snd (α:=ℕ) (β:=ℕ))
  apply ((sum_pr B).comp x y).of_eq
  rintro ⟨u,v⟩
  change sum B (Nat.pair 0 u) (Nat.pair 0 v) ↔ _
  simp [sum,lab]

def next : Presentation := Presentation.family (fun _ => tree (edge B 0))
  ((tree_pr B).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  (fun _ => ordered B 0) 0

theorem next_primitive : NoSearch (next B).index := Presentation.family_noSearch _ _ _ _

theorem next_grows : ω ^ B.otp < (next B).otp := by
  letI := B.wo
  change ω ^ type B.lt < type (tree (edge B 0))
  apply power
  intro a b h m
  have k : 1 ∈ B.index.eval (Nat.pair a (lab b)) := by
    rw [B.computes,if_pos h];exact Part.mem_some _
  obtain ⟨t,p⟩ := Nat.Partrec.Code.evaln_complete.mp k
  refine ⟨Nat.pair a (Nat.pair t (m+1)),Nat.lt_of_succ_le ((Nat.right_le_pair _ _).trans
    (Nat.right_le_pair _ _)),by simp [lab],?_⟩
  simp only [edge,Nat.rec_zero,cert,lab,Nat.unpair_pair]
  exact p

theorem next_read {P : N → Prop} (t : Transfer standard W P) (R : Raw W) (x y : N) :
    W (indexOf (next B).index) x y → slice R (index B) R.zero x y := by
  let σ : ℕ → R5KZero.Symbol := fun i => if i = 0 then .param else if i = 1 then .fixed zeroIndex
    else if i = 2 then .both (index B) else .fixed (indexOf (next B).index)
  let p := all' 0 (arr (.rel 0 0 0) (arr (.rel 1 0 0)
    (all' 0 (all' 1 (arr (.rel 3 0 1) (.rel 2 0 1))))))
  have read {U : Type} {V : ℕ → U → U → Prop} (A : Raw V) (k : U) (Q : U → Prop) (ρ : ℕ → U) :
      p.Real (R5KZero.interpret A k ∘ σ) Q ρ ↔ (k = A.zero →
        ∀ u v, V (indexOf (next B).index) u v → slice A (index B) k u v) := by
    simp only [p,real_all,real_arr,Fml.Real,Function.comp_apply,Function.update_self,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
    change (∀ z, k = z → V zeroIndex z z → ∀ u v,
      V (indexOf (next B).index) u v → slice A (index B) k u v) ↔ _
    simp only [A.zero_graph]
    exact ⟨fun f e => f k rfl e,fun f z e a => f (e.trans a)⟩
  apply (read R R.zero P (fun _ => R.zero)).mp _ rfl
  apply R5KZero.parameters t R σ p (by simp [p,all',arr,Fml.Pure])
  intro k ρ
  apply (read Raw.standardModel k _ ρ).mpr
  rintro rfl
  rw [standard_order]
  change ∀ u v, _ → slice RawModel.standardModel.toRaw (index B) 0 u v
  rw [nat_slice]
  exact fun _ _ => id

theorem next_proven (h : Proven arithmeticTruth Γ B) : Proven arithmeticTruth Γ (next B) := by
  apply complete
  intro U _ V E non base hyp
  let m : ModelOf numberTruth V E := ⟨non,base⟩
  have ih : Induct E (V (indexOf B.index)) := by
    obtain ⟨A,a⟩ := non
    exact (real_inductionOn _ _ _).mp (sound h base hyp (fun _ => Classical.arbitrary U)
      (fun _ => A) (fun _ => a))
  apply induction_valid
  intro Y hy prog
  obtain ⟨O,ord,z,s,pred⟩ := (OmegaY.PTO.Sentence.raw_of_truth m).raw
  obtain ⟨o,zero,R,eq⟩ := RawModel.of_raw O ord z s pred (m.ti_with hy)
  obtain ⟨f,u⟩ := R5KClosure.transfer B R (m.transfer Y)
  have d : Ad R.M Y := by rw [Ad,eq];exact Definable.predicate _ _
  have ad : Ad R.M (V f R.zero) := R.relation f (R.M.K _) R.M.idFn
  have ti : TI R.M (V (indexOf B.index)) := by
    intro Z hz
    rw [Ad,eq] at hz
    exact ih Z (m.closed hy hz)
  apply kb_induction R ad (fun x hx i => u.base x i hx) ti Y d
  exact fun x a => prog x fun y e => a y (u.kb _ _ _ (next_read B (m.transfer Y) R.toRaw y x e))

theorem cofinal (h : Proven arithmeticTruth Γ B) (n : ℕ) :
    ∃ T, NoSearch T.index ∧ Proven strongBase Γ T ∧
      (fun a : Ordinal.{0} => ω ^ a)^[n] (Order.succ B.otp) ≤ T.otp := by
  have p : ∃ A, NoSearch A.index ∧ Proven arithmeticTruth Γ A ∧
      (fun a : Ordinal.{0} => ω ^ a)^[n] (Order.succ B.otp) ≤ A.otp := by
    induction n with
    | zero => exact ⟨_,next_primitive B,next_proven B h,Order.succ_le_iff.mpr (starts B)⟩
    | succ n ih =>
      obtain ⟨A,_,q,l⟩ := ih
      refine ⟨_,next_primitive A,next_proven A q,?_⟩
      rw [Function.iterate_succ_apply']
      exact (opow_le_opow_right omega0_pos l).trans (next_grows A).le
  obtain ⟨A,ns,q,l⟩ := p
  obtain ⟨T,u,v,w⟩ := strong_cofinal ns q
  exact ⟨_,u,v,l.trans w⟩
end
end R5BhoPto
