import R5TranslateCombinedEval
import R5TranslateLowView
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ClockQuery
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateVerified R5TranslateLow
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics
open R5UpperTruth (Frame MemAt EqualTruth Both memAt_iff)
open R5TranslatePool (Diagram AtomRule Maps)
open R5TranslateRows (Decoder succ)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {F : Frame L} {G : L.M} {J : F.Context G}
    {A : AtomRule (inL V)} {Q : Diagram R A} {Y : Obj V}
    {p q x y d w n b e i : N L} {f g v u : Obj V} {σ τ : Env L}

/-- 任意仍可能访问的地址高于下一个绑定名。附带性质可记录实际槽和类型。 -/
def Slots (R : RawModel (E L)) (σ : Env L) (e p : N L) (P : ℕ → N L → Obj V → Prop) :=
  ∀ j, j ≤ 2 → ∀ i, i < width R p → R.S (dep R p) < dest R j e i ∧ P j i (σ false (dest R j e i))

variable {P S : ℕ → N L → Obj V → Prop} {j : ℕ} {a : Obj V}

theorem Slots.narrow (h : Slots R σ e p P) (m : dep R q ≤ dep R p) (l : width R q ≤ width R p) :
    Slots R σ e q P := by
  intro k hk y hy
  obtain ⟨r,t⟩ := h k hk y (hy.trans_le l)
  rw [R.s] at r ⊢
  exact ⟨((R.M.next _ _).mpr (R.M.lt_next_iff.mpr m)).trans_lt r,t⟩

theorem Slots.neg (h : Slots R σ e (R5UpperTranslation.neg R p) P) (c : Call R e (R5UpperTranslation.neg R p)) : Slots R σ e p P := by
  obtain ⟨_,_,_,_,r⟩ := c.step
  have t := r.2.2.2.1 (R.left_pair _ _)
  simp only [R5UpperTranslation.neg,R.right_pair] at t
  exact h.narrow t.2.1.ge t.2.2.1.ge

theorem Slots.and (h : Slots R σ e (Con R p q) P) (c : Call R e (Con R p q)) :
    Slots R σ e p P ∧ Slots R σ e q P := by
  obtain ⟨_,_,_,_,r⟩ := c.step
  have t := r.2.2.2.2.1 (R.left_pair _ _)
  simp only [Con,R.right_pair,R.left_pair] at t
  obtain ⟨d₁,d₂⟩ := bounds t.2.2.1
  obtain ⟨w₁,w₂⟩ := bounds t.2.2.2.1
  exact ⟨h.narrow d₁ w₁,h.narrow d₂ w₂⟩

theorem Slots.arr (h : Slots R σ e (imp R p q) P) (c : Call R e (imp R p q)) : Slots R σ e q P :=
  (((h.neg c).and c.neg.1).2).neg c.neg.1.and.2.1

theorem Slots.quant (h : Slots R σ e p P) (c : Call R e p) (t : Binder R j p q)
    (now : S j R.zero a) (old : ∀ k i z, P k i z → S k (if k=j then R.S i else i) z) :
    Slots R (push σ false (fresh R q) a) (R5TranslateLow.bind R j e (fresh R q)) q S := by
  obtain ⟨_,⟨_,_,r⟩,_⟩ := c.quant t
  have m : R.S (dep R q) < fresh R q := by unfold fresh; rw [R.s]; exact R.M.lt_next _
  intro k hk i hi
  have update : R5TranslateLow.Update R j (width R q) e (fresh R q) := r.2.2.1.2
  rcases update.classify hk hi with ⟨rfl,rfl,u⟩|⟨l,v,t',u⟩
  · rw [u]
    exact ⟨m,by simpa only [push,and_self,↓reduceIte] using now⟩
  obtain ⟨f,b⟩ := h k hk l (r.2.1.symm ▸ v)
  rw [r.1] at f
  have z : fresh R q < dest R k e l := f
  rw [u]
  refine ⟨m.trans z,?_⟩
  simp only [push,z.ne',and_false,↓reduceIte]
  have g := old k l _ b
  split at t' <;> rename_i eq
  · simpa only [if_pos eq,← t'] using g
  simpa only [if_neg eq,← t'] using g

theorem Slots.top (h : Slots R σ e (someF R p) P) (c : Call R e (someF R p))
    (now : S 2 R.zero a) (old : ∀ k i z, P k i z → S k (if k=2 then R.S i else i) z) :
    Slots R (push σ false (fresh R (R5UpperTranslation.neg R p)) a) (R5TranslateLow.bind R 2 e (fresh R (R5UpperTranslation.neg R p))) p S := by
  have t : Binder R 2 (allF R 2 (R5UpperTranslation.neg R p)) (R5UpperTranslation.neg R p) :=
    .inr (.inr ⟨rfl,num R 1,fun u => (by decide : (1:ℕ)≠0)
      (R5TranslateEnd.digits R (show num R 1=num R 0 from u)),rfl⟩)
  exact ((h.neg c).quant c.neg.1 t now old).neg (c.neg.1.quant t).2.2

def actual (R : RawModel (E L)) (σ : Env L) (b n : N L) :=
  push (push (push (push σ false (Fname R b) n.val) false (iname R b) (R.S n).val)
    false (Hname R b) (R.S (R.S n)).val) false (xname R b) (R.S (R.S (R.S n))).val

def Old (F : Frame L) (v : Obj V) (j : ℕ) (t : Obj V) :=
  ∃ u, Graph.Entry (inL V) v t u ∧ Mem (inL V) u (domain F j)

def Start (R : RawModel (E L)) (F : Frame L) (v : Obj V) (n : N L) (j : ℕ) (i : N L) (t : Obj V) :=
  Old F v j t ∨ (j=2 ∧ i=R.S R.zero ∧ t=n.val) ∨ (j=1 ∧ i=R.S R.zero ∧ t=(R.S n).val) ∨
    (j=2 ∧ i=R.zero ∧ t=(R.S (R.S n)).val) ∨ (j=1 ∧ i=R.zero ∧ t=(R.S (R.S (R.S n))).val)

/-- 四次绑定均来自实际 Forest 的更新等式。族 1 是整张表，实数 1 是行号。 -/
theorem start (c : Call R (e₀ R b) (ax R b)) (a : cover R (dep R (ax R b)) (ax R b))
    (t : TypedAt R F σ v n.val (dep R (ax R b)) (width R (ax R b))) :
    Slots R (actual R σ b n) (e₄ R b) b (Start R F v n) := by
  let P₀ := fun j (_ : N L) z => Old F v j z
  let P₁ := fun j i z => Old F v j z ∨ j=2 ∧ i=R.zero ∧ z=n.val
  let P₂ := fun j i z => P₁ j i z ∨ j=1 ∧ i=R.zero ∧ z=(R.S n).val
  let P₃ := fun j i z => Old F v j z ∨ (j=2 ∧ i=R.S R.zero ∧ z=n.val) ∨
    (j=1 ∧ i=R.zero ∧ z=(R.S n).val) ∨ j=2 ∧ i=R.zero ∧ z=(R.S (R.S n)).val
  have s : Slots R σ (e₀ R b) (ax R b) P₀ := initial_slots a.1 t
  have c₁ := c.arr.2.1
  have s₁ := (s.arr c).top (S:=P₁) (a:=n.val) c₁ (.inr ⟨rfl,rfl,rfl⟩) (fun _ _ _ k => .inl k)
  have c₂ := c₁.someF.1
  have t₂ : Binder R 1 (rows R b) (stage R b) := .inr (.inl ⟨rfl,rfl⟩)
  have s₂ := s₁.quant (S:=P₂) (a:=(R.S n).val) c₂ t₂ (.inr ⟨rfl,rfl,rfl⟩) (by
    rintro _ _ _ (k|⟨rfl,rfl,rfl⟩)
    · exact .inl (.inl k)
    exact .inl (.inr ⟨rfl,rfl,rfl⟩))
  have c₃ := (c₂.quant t₂).2.2
  have c₄ := c₃.arr.2.1
  have s₃ := (s₂.arr c₃).top (S:=P₃) (a:=(R.S (R.S n)).val) c₄
    (.inr (.inr (.inr ⟨rfl,rfl,rfl⟩))) (by
      rintro _ _ _ ((h|⟨rfl,rfl,rfl⟩)|⟨rfl,rfl,rfl⟩)
      · exact .inl h
      · exact .inr (.inl ⟨rfl,rfl,rfl⟩)
      exact .inr (.inr (.inl ⟨rfl,rfl,rfl⟩)))
  have c₅ := c₄.someF.1
  have t₄ : Binder R 1 (allF R 1 (bit R b)) (bit R b) := .inr (.inl ⟨rfl,rfl⟩)
  have s₄ := (s₃.and c₅).2.quant (S:=Start R F v n) (a:=(R.S (R.S (R.S n))).val) c₅.and.2.1 t₄
    (.inr (.inr (.inr (.inr ⟨rfl,rfl,rfl⟩)))) (by
      rintro _ _ _ (h|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
      · exact .inl h
      · exact .inr (.inl ⟨rfl,rfl,rfl⟩)
      · exact .inr (.inr (.inl ⟨rfl,rfl,rfl⟩))
      exact .inr (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩))))
  have c₆ := (c₅.and.2.1.quant t₄).2.2
  exact ((s₄.and c₆).1).arr c₆.and.1

end
end R5ClockQuery
