import R5TranslateCombinedRead

/-! 时钟的域测试实际读取第一族参数和第二次追加的实数。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5TranslateCombined.Eval
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics R5TranslateLow
open R5TranslateRows (Decoder succ)
open R5TranslateVerified (dep Con Rel ga)
open R5TranslatePool (Diagram AtomRule)
open R5UpperTruth (memAt_iff)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {F : R5UpperTruth.Frame L} {G : L.M} {K : F.Context G}
    {A : AtomRule (inL V)} {Q : Diagram R A} {Y : Obj V}
    {p q e b n : N L} {f g v : Obj V} {σ : Env L}

private theorem neg_width (h : Call R e (neg R p)) : width R (neg R p) = width R p := by
  obtain ⟨_,_,_,_,t⟩ := h.step
  have a := t.2.2.2.1 (R.left_pair _ _)
  simp only [neg,R.right_pair] at a
  exact a.2.2.1

private theorem con_width (h : Call R e (Con R p q)) :
    width R p ≤ width R (Con R p q) ∧ width R q ≤ width R (Con R p q) := by
  obtain ⟨_,_,_,_,t⟩ := h.step
  have a := t.2.2.2.2.1 (R.left_pair _ _)
  simp only [Con,R.right_pair,R.left_pair] at a
  exact bounds a.2.2.2.1

def τ₂ (R : RawModel (E L)) (b n : N L) (σ : Env L) :=
  push (push σ false (Fname R b) n.val) false (iname R b) (R.S n).val

def τ₃ (R : RawModel (E L)) (b n : N L) (σ : Env L) :=
  push (τ₂ R b n σ) false (Hname R b) (R.S (R.S n)).val

def τ₄ (R : RawModel (E L)) (b n : N L) (σ : Env L) :=
  push (τ₃ R b n σ) false (xname R b) (R.S (R.S (R.S n))).val

local instance gateM : Nonempty L.M := ⟨L.numObj⟩
private theorem neg_dep (h : Call R e (neg R p)) : dep R (neg R p) = dep R p := by
  obtain ⟨_,_,_,_,t⟩ := h.step
  have a := t.2.2.2.1 (R.left_pair _ _)
  simp only [neg,R.right_pair] at a
  exact a.2.1

private theorem con_dep (h : Call R e (Con R p q)) :
    dep R p ≤ dep R (Con R p q) ∧ dep R q ≤ dep R (Con R p q) := by
  obtain ⟨_,_,_,_,t⟩ := h.step
  have a := t.2.2.2.2.1 (R.left_pair _ _)
  simp only [Con,R.right_pair,R.left_pair] at a
  exact bounds a.2.2.1


theorem gate_slots (h : Reading F Q (e₀ R b) (ax R b) n σ v f) :
    let z := σ false (dest R 2 (e₀ R b) R.zero)
    (∃ I : F.B.model.F, Graph.Entry (inL V) v z I.val.val) ∧
    τ₂ R b n σ false (dest R 1 (e₂ R b) R.zero) = (R.S n).val ∧
    τ₂ R b n σ false (dest R 2 (e₂ R b) (R.S R.zero)) = z := by
  have a := h.call.arr.2.1
  have ne : num R 1 ≠ R.zero := fun t => (by decide : (1:ℕ)≠0)
    (R5TranslateEnd.digits R (show num R 1 = num R 0 from t))
  obtain ⟨_,⟨_,_,q₁⟩,c⟩ := a.neg.1.quant (j:=2) (q:=neg R (rows R b)) (.inr (.inr ⟨rfl,_,ne,rfl⟩))
  obtain ⟨_,⟨_,_,q₂⟩,s⟩ := c.neg.1.quant (j:=1) (q:=stage R b) (.inr (.inl ⟨rfl,rfl⟩))
  have g : Call R (e₂ R b) (Rel R R.zero R.zero (R.S R.zero)) := s.arr.1
  obtain ⟨_,_,_,_,k⟩ := g.step
  have t := k.2.1 (R.left_pair _ _)
  simp only [R5TranslateVerified.Rel,R.left_pair,R.right_pair] at t
  have y : R.S R.zero < width R (stage R b) :=
    (inside t.1.2).2.trans_le ((con_width s.neg.1).1.trans (neg_width s).symm.le)
  have lt : R.zero < R.S R.zero := by rw [R.s]; exact R.M.lt_next _
  have x : R.zero < width R (neg R (rows R b)) := by
    rw [neg_width c,q₂.2.1]; exact lt.trans y
  have w : R.zero < width R (ax R b) := by
    apply lt_of_lt_of_le _ (((con_width h.call.neg.1).2.trans (neg_width h.call).symm.le))
    rw [neg_width h.call.neg.1.and.2.1,R5TranslateLow.someF,neg_width a,q₁.2.1]
    exact x
  have l := h.bound 2 le_rfl _ w
  obtain ⟨I,r,mi⟩ := l.2
  obtain ⟨I,rfl⟩ := (F.fam_iff _).mp mi
  have eq : dest R 1 (e₂ R b) R.zero = iname R b := q₂.2.2.1.2.2.1.1
  have eq' : dest R 2 (e₂ R b) (R.S R.zero) = dest R 2 (e₀ R b) R.zero :=
    (q₂.2.2.1.2.2.2 _ y).trans (q₁.2.2.1.2.2.2.2 _ x)
  refine ⟨⟨I,r⟩,by simp [τ₂,eq,push],?_⟩
  have old : R.S (dep R (someF R (rows R b))) < dest R 2 (e₀ R b) R.zero := by
    have la : dep R (someF R (rows R b)) ≤ dep R (ax R b) :=
      (neg_dep h.call.neg.1.and.2.1).symm.le.trans ((con_dep h.call.neg.1).2.trans (neg_dep h.call).symm.le)
    exact (h.bound.narrow la le_rfl 2 le_rfl _ w).1
  rw [R5TranslateLow.someF,neg_dep a,q₁.1] at old
  have n₁ : dest R 2 (e₀ R b) R.zero ≠ Fname R b := old.ne'
  rw [neg_dep c,q₂.1] at old
  have n₂ : dest R 2 (e₀ R b) R.zero ≠ iname R b := by
    have u : iname R b < R.S (iname R b) := by rw [R.s]; exact R.M.lt_next _
    exact (u.trans old).ne'
  simp [τ₂,eq',push,n₁,n₂]

theorem gate_iff (T : Tags K Q) (h : Reading F Q (e₀ R b) (ax R b) n σ v f)
    {I W : F.B.model.F} {i : F.B.model.R} {u w : Obj V}
    (r : Graph.Entry (inL V) v (σ false (dest R 2 (e₀ R b) R.zero)) I.val.val)
    (mu : Mem (inL V) u F.d) (au : Val.Append (inL V) v W.val.val u)
    (aw : Val.Append (inL V) u i.val.val w)
    (t : Reading F Q (e₂ R b) (gate R) (R.S (R.S n)) (τ₂ R b n σ) w g) :
    Graph.Entry (inL V) F.t g w ↔ F.B.model.upper i I := by
  have a : Reading F Q (e₂ R b) (R5TranslateVerified.Rel R R.zero R.zero (R.S R.zero))
      (R.S (R.S n)) (τ₂ R b n σ) w g := t
  obtain ⟨x,y,ex,_,ey,_,eq⟩ := a.element T
  obtain ⟨_,j,k⟩ := gate_slots h
  rw [j] at ex
  rw [k] at ey
  have lu := kp_push_length L.H.innerCore F.row mu h.length (succ R _) au
  have ei : Graph.Entry (inL V) w (R.S n).val i.val.val :=
    (aw.kp_entry L.H.innerCore lu).mpr (.inr ⟨rfl,rfl⟩)
  rw [t.length.single ex ei,t.length.single ey ((app_sub aw).move ((app_sub au).move r))] at eq
  exact eq
end
end R5TranslateCombined.Eval
