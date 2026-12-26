import R5TranslateEndImage

/-! 保留原始标签。env 在内部数域中不要求单射。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5TranslateEnd
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy.ThreeSort.Arithmetic
open R5UpperTranslation R5UpperKB
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))

abbrev PositionAtom (V : Relation U) := Obj V → ℕ → Obj V → Obj V → Obj V → Prop

noncomputable def RenderAt (A : PositionAtom V) : Formula → Obj V → Env L → Obj V → Prop
  | .eq i j, n, σ, f => ∃ v, Node (inL V) f n 0 v ∧
      Graph.Pair (inL V) v (σ false (num R i)) (σ false (num R j))
  | .rel k i j, n, σ, f => A n k (σ false (num R i)) (σ false (num R j)) f
  | .neg p, n, σ, f => ∃ v, Node (inL V) f n 2 v ∧ RenderAt A p n σ v
  | .and p q, n, σ, f => ∃ z v w, Node (inL V) f n 3 z ∧ Graph.Pair (inL V) z v w ∧
      RenderAt A p n σ v ∧ RenderAt A q n σ w
  | .ex i p, n, σ, f => ∃ m v, Node (inL V) f n 4 v ∧ Check.Succ (inL V) n m ∧
      RenderAt A p m (push σ false (num R i) n) v
  | _, _, _, _ => False

abbrev AtLabel (V : Relation U) := ℕ → Obj V → Obj V → Obj V → Obj V → Prop

inductive Stencil (Z : AtLabel V) : Formula → Obj V → Env L → Obj V → Prop where
  | eq {i j n σ f v} : Node (inL V) f n 0 v →
      Graph.Pair (inL V) v (σ false (num R i)) (σ false (num R j)) → Stencil Z (.eq i j) n σ f
  | rel {k i j n σ f} : Z k n (σ false (num R i)) (σ false (num R j)) f →
      Stencil Z (.rel k i j) n σ f
  | neg {p n σ f v} : Node (inL V) f n 2 v → Stencil Z p n σ v → Stencil Z (.neg p) n σ f
  | and {p q n σ f z v w} : Node (inL V) f n 3 z → Graph.Pair (inL V) z v w →
      Stencil Z p n σ v → Stencil Z q n σ w → Stencil Z (.and p q) n σ f
  | ex {i p n σ f m v} : Node (inL V) f n 4 v → Check.Succ (inL V) n m →
      Stencil Z p m (push σ false (num R i) n) v → Stencil Z (.ex i p) n σ f

variable {n f : Obj V} {σ : Env L} {p : Formula}

theorem stencil {A : PositionAtom V} (t : RenderAt R A p n σ f) :
    Stencil R (fun k m => A m k) p n σ f := by
  induction p generalizing n σ f with
  | eq i j => obtain ⟨_,a,b⟩ := t; exact .eq a b
  | rel k i j => exact .rel t
  | neg p ih => obtain ⟨_,v,a⟩ := t; exact .neg v (ih a)
  | and p q ih jh => obtain ⟨_,_,_,v,w,a,b⟩ := t; exact .and v w (ih a) (jh b)
  | ex i p ih => obtain ⟨_,_,v,w,a⟩ := t; exact .ex v w (ih a)
  | mem | exSet => exact False.elim t

theorem by_label {A : Atom L} {u : ℕ → N L} (t : Render R A u p n σ f) :
    Stencil R (fun k m => A m (u k)) p n σ f := by
  induction p generalizing n σ f with
  | eq i j => obtain ⟨_,a,b⟩ := t; exact .eq a b
  | rel k i j => exact .rel t
  | neg p ih => obtain ⟨_,v,a⟩ := t; exact .neg v (ih a)
  | and p q ih jh => obtain ⟨_,_,_,v,w,a,b⟩ := t; exact .and v w (ih a) (jh b)
  | ex i p ih => obtain ⟨_,_,v,w,a⟩ := t; exact .ex v w (ih a)
  | mem | exSet => exact False.elim t

theorem forget_label {A : Atom L} {u : ℕ → N L}
    (t : Stencil R (fun k m => A m (u k)) p n σ f) : Render R A u p n σ f := by
  induction t with
  | eq a b => exact ⟨_,a,b⟩
  | rel a => exact a
  | neg v _ ih => exact ⟨_,v,ih⟩
  | and v w _ _ ih jh => exact ⟨_,_,_,v,w,ih,jh⟩
  | ex v w _ ih => exact ⟨_,_,v,w,ih⟩

end
end R5TranslateEnd
