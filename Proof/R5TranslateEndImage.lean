import R5TranslateEndGuard

/-! 只遍历外部固定树，原码和两个槽环境的自变量取遍整个内部数域。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5TranslateEnd
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy.ThreeSort.Arithmetic
open R5UpperTranslation R5UpperKB
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))

theorem digits : Function.Injective (num R) := by
  suffices StrictMono (num R) from this.injective
  apply strictMono_nat_of_lt_succ
  intro i
  rw [num,R.s]; exact R.M.lt_next _

private theorem fields {x k : N L} (a : Syntax R x k) :
    (R.left k = num R 3 → R5UpperTranslation.Child R k (R.right k)) ∧
    (R.left k = num R 4 → R5UpperTranslation.Child R k (R.left (R.right k)) ∧
      R5UpperTranslation.Child R k (R.right (R.right k))) ∧
    (R.left k = num R 5 → R5UpperTranslation.Child R k (R.right (R.right k))) := by
  rcases a.root R with ⟨t,_⟩|⟨t,_⟩|⟨t,_⟩|⟨t,c,_⟩|⟨t,c,v,_⟩|⟨t,c,_⟩|⟨t,_⟩ <;>
    simp [(digits R).eq_iff, *]

theorem neg_child {x p : N L} (a : Syntax R x (neg R p)) :
    R5UpperTranslation.Child R (neg R p) p := by
  simpa only [neg,R.right_pair] using (fields R a).1 (R.left_pair _ _)

def both (p q : N L) := R.pair (num R 4) (R.pair p q)

theorem and_child {x p q : N L} (a : Syntax R x (both R p q)) :
    R5UpperTranslation.Child R (both R p q) p ∧ R5UpperTranslation.Child R (both R p q) q := by
  simpa only [both,R.right_pair,R.left_pair] using (fields R a).2.1 (R.left_pair _ _)

theorem ex_child {x i p : N L} (a : Syntax R x (ex R 5 i p)) :
    R5UpperTranslation.Child R (ex R 5 i p) p := by
  simpa only [ex,R.right_pair] using (fields R a).2.2 (R.left_pair _ _)

variable {I : Image L} {pool T : Obj V} {h : N L}

theorem shape_imp (a : Layout R pool I) {p q x : N L} {σ : Env L} {n f : Obj V}
    (w : Syntax R x (imp R p q)) (i : I (imp R p q) n σ f) :
    ∃ g t, I p n σ g ∧ I q n σ t ∧ Imp (inL V) n f g t := by
  have c := neg_child R w
  have j := w.child R c
  have k := and_child R j
  have l := neg_child R (j.child R k.2)
  obtain ⟨y,u,iy⟩ := a.neg i (R.left_pair _ _) (by simpa only [imp,neg,R.right_pair] using c)
  simp only [imp,neg,R.right_pair] at iy
  obtain ⟨z,g,v,b,r,ig,iv⟩ := a.and iy (R.left_pair _ _)
    (by simpa only [both,neg,R.right_pair,R.left_pair] using k.1)
    (by simpa only [both,neg,R.right_pair] using k.2)
  simp only [R.left_pair,R.right_pair] at ig iv
  obtain ⟨t,e,it⟩ := a.neg iv (R.left_pair _ _) (by simpa only [neg,R.right_pair] using l)
  simp only [R.right_pair] at it
  exact ⟨g,t,ig,it,y,z,v,u,b,r,e⟩

def Project (pool T : Obj V) (I : Image L) := ∀ p (n : N L) f,
    (Mem (inL V) f pool ∧ Graph.Entry (inL V) T (R.pair p n).val f) ↔ ∃ σ, I p n.val σ f

def arity {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G) : N L :=
  ⟨J.n,J.fin _ L.H.same_numbers.1⟩

theorem last_syntax (a : Check R h) : ∃ x, Syntax R x (lastProg.val R (R.right h)) := by
  rw [← a.last R]
  exact ⟨_,(a.step R (by rw [R.s]; exact R.M.lt_next _)).1⟩

variable {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)

theorem incompatible (u : Strict R h) (a : Layout R pool I) (r : Project R pool T I)
    {f : Obj V} (e : J.End f) :
    ¬(Mem (inL V) f pool ∧ Graph.Entry (inL V) T
      (R.pair (lastProg.val R (R.right h)) (arity J)).val f) := by
  intro m
  obtain ⟨σ,o⟩ := (r _ _ _).mp m
  obtain ⟨b,d,_,k⟩ := split_head R u
  obtain ⟨p,q,t⟩ := source_imp R b d (R.right (R.right h))
  obtain ⟨x,w⟩ := last_syntax R u.1
  rw [k,t] at o w
  obtain ⟨_,_,_,_,v⟩ := shape_imp R a w o
  exact end_ne_imp F J e v

abbrev Atom (L : Layer V) := Obj V → N L → Obj V → Obj V → Obj V → Prop

noncomputable def Render (A : Atom L) (u : ℕ → N L) : Formula → Obj V → Env L → Obj V → Prop
  | .eq i j, n, σ, f => ∃ v, Node (inL V) f n 0 v ∧
      Graph.Pair (inL V) v (σ false (num R i)) (σ false (num R j))
  | .rel k i j, n, σ, f => A n (u k) (σ false (num R i)) (σ false (num R j)) f
  | .neg p, n, σ, f => ∃ v, Node (inL V) f n 2 v ∧ Render A u p n σ v
  | .and p q, n, σ, f => ∃ z v w, Node (inL V) f n 3 z ∧ Graph.Pair (inL V) z v w ∧
      Render A u p n σ v ∧ Render A u q n σ w
  | .ex i p, n, σ, f => ∃ m v, Node (inL V) f n 4 v ∧ Check.Succ (inL V) n m ∧
      Render A u p m (push σ false (num R i) n) v
  | _, _, _, _ => False

end
end R5TranslateEnd
