import R5TranslateLogicAtom

/-! 每对译本循原构造子给出 Aligned。压入的两个新槽只能互相配对。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5TranslateLogic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef Parse
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5TranslatePool
open R5TruthLogic (Aligned)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} [LinearOrder (N L)]
    [_root_.Zero (N L)] {R : RawModel (E L)} {D : AtomRule (inL V)} {Q : Diagram R D}
    {M : Mode (inL V)} {n m f g base : Obj V} {σ τ : Env L} {p e l limit : N L}
    {P : Obj V → Obj V → Prop}

theorem pass_down (a : Agree (R:=R) M e p σ τ) (b : p < limit) {k q : N L}
    (d : Down R l e p k q) (c : R5UpperTranslation.Child R p k) (s : M.Scale n m)
    (u : Q.I k n σ f) (v : Q.I q m τ g) : Pairs Q M l limit f g := by
  obtain ⟨z,_,t,rfl,x,y⟩ := d
  refine ⟨z,k,c.1.trans b,t,n,m,σ,τ,s,u,v,?_⟩
  rintro j i _ ⟨h,r,rfl⟩
  apply a
  cases j
  · exact x _ h r
  exact y _ h r

theorem pass_bind (a : Agree (R:=R) M e p σ τ) (b : p < limit) (s : M.Scale n m)
    (u : Q.I p n σ f) (v : Q.I (target R e) m τ g)
    (inc : ∀ i j, Pairs Q M l limit i j → P i j)
    (j : Bool) (t : R.left p = num R (if j then 6 else 5))
    (z : R.left p = R.left (target R e)) (d : Bind R j l e p) :
    Aligned (inL V) P M.Slots n m f g := by
  have c {k h} (r : Syntax R h k) (o : R.left k = num R (if j then 6 else 5)) :=
    (R5TranslateRows.children r).2.2 (by rw [o]; cases j; exact .inl rfl; exact .inr rfl)
  obtain ⟨_,r⟩ := u.1
  obtain ⟨_,w⟩ := v.1
  obtain ⟨_,_,y,si,x⟩ := Q.layout.bind j u t (c r t)
  obtain ⟨_,_,y',sj,x'⟩ := Q.layout.bind j v (z.symm.trans t) (c w (z.symm.trans t))
  obtain ⟨k,_,live,q,keep,cross⟩ := d
  have ext := s.extend L.H.innerCore
  refine .inr (.inr (.inr ⟨_,_,y,y',inc _ _ ⟨k,_,(c r t).1.trans b,live,_,_,_,push τ j (R.left (R.right (target R e))) m,
    s.more L.H.innerCore si sj,x,?_,?_⟩,ext.2⟩))
  · rw [q]; exact x'
  rintro h i _ ⟨hi,o,rfl⟩
  by_cases eq : h=j
  · subst h
    rcases cross i hi o with ⟨r,y⟩|⟨r,y,u'⟩
    · rw [y,r]; simp only [push,and_self,↓reduceIte]; exact ext.1
    simp only [push,r,y,and_false,↓reduceIte]; exact a _ _ _ u'
  have ne : h = !j := by cases h <;> cases j <;> first | rfl | exact (eq rfl).elim
  subst h
  simp only [push,eq,false_and,↓reduceIte]; exact a _ _ _ (keep i hi o)

def Atoms (D : AtomRule (inL V)) (M : Mode (inL V)) (P : Obj V → Obj V → Prop) :=
  ∀ {n m a i j x y f g}, M.Scale n m → D.read n a i j f → D.read m a x y g →
    M.Slots i x → M.Slots j y → Well (inL V) f n → Well (inL V) g m → Aligned (inL V) P M.Slots n m f g

theorem pair_step (forest : Forest R l limit) (atom : Atoms D M P)
    (inc : ∀ i j, Pairs Q M l limit i j → P i j) (wf : Well (inL V) f n) (wg : Well (inL V) g m)
    (o : Pairs Q M l limit f g) : Aligned (inL V) P M.Slots n m f g := by
  obtain ⟨e,p,b,live,n',m',σ,τ,s,u,v,a⟩ := o
  obtain rfl := same_arity wf (Q.layout.well u).1
  obtain rfl := same_arity wg (Q.layout.well v).1
  obtain ⟨_,r⟩ := u.1
  obtain ⟨_,w⟩ := v.1
  obtain ⟨t,h⟩ := forest p b r.1 e live.1 live
  rcases h with ⟨j,i,k⟩|⟨j,d,i,k⟩|⟨j,i,k⟩|⟨j,d⟩|⟨j,d,d'⟩|⟨j,d⟩|⟨j,d⟩
  · obtain ⟨_,x,q⟩ := Q.layout.atom false u j
    obtain ⟨_,y,z⟩ := Q.layout.atom false v (t.symm.trans j)
    exact .inl ⟨_,_,_,_,_,_,q,z,a _ _ _ i,a _ _ _ k,.inl ⟨x,y⟩⟩
  · obtain ⟨_,_,_,s₁,b₁⟩ := u
    obtain ⟨_,_,_,s₂,b₂⟩ := v
    have z := Q.rel s₁ b₁ j
    rw [d] at z
    exact atom s z (Q.rel s₂ b₂ (t.symm.trans j)) (a _ _ _ i) (a _ _ _ k) wf wg
  · obtain ⟨_,x,q⟩ := Q.layout.atom true u j
    obtain ⟨_,y,z⟩ := Q.layout.atom true v (t.symm.trans j)
    exact .inl ⟨_,_,_,_,_,_,q,z,a _ _ _ i,a _ _ _ k,.inr ⟨x,y⟩⟩
  · have c := (R5TranslateRows.children r).1 j
    obtain ⟨_,x,q⟩ := Q.layout.neg u j c
    obtain ⟨_,y,z⟩ := Q.layout.neg v (t.symm.trans j) ((R5TranslateRows.children w).1 (t.symm.trans j))
    exact .inr (.inl ⟨_,_,x,y,inc _ _ (pass_down a b d c s q z)⟩)
  · obtain ⟨c,h⟩ := (R5TranslateRows.children r).2.1 j
    obtain ⟨i,k⟩ := (R5TranslateRows.children w).2.1 (t.symm.trans j)
    obtain ⟨_,_,_,x,q,u₁,u₂⟩ := Q.layout.and u j c h
    obtain ⟨_,_,_,y,z,v₁,v₂⟩ := Q.layout.and v (t.symm.trans j) i k
    exact .inr (.inr (.inl ⟨_,_,_,_,_,_,x,y,q,z,inc _ _ (pass_down a b d c s u₁ v₁),
      inc _ _ (pass_down a b d' h s u₂ v₂)⟩))
  · exact pass_bind a b s u v inc false j t d
  exact pass_bind a b s u v inc true j t d

theorem alignment (uniform : Uniform L D base) (sub : Sub (inL V) base M.base)
    (forest : Forest R l limit) (h : Pairs Q M l limit f g) :
    ∃ P, R5TruthLogic.BinaryDef (inL V) P ∧ P f g ∧
      ∀ a b n m, Well (inL V) a n → Well (inL V) b m → P a b → Aligned (inL V) P M.Slots n m a b := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨k,t⟩ := uniform
  obtain ⟨r,c,y⟩ := bounded_macros M L k
  let P := fun a b => Pairs Q M l limit a b ∨ Graph.Entry (inL V) r a b
  have inc (x z) (d : Graph.Entry (inL V) r x z) (_ : Mem (inL V) x L.c) (_ : Mem (inL V) z L.c) : P x z := .inr d
  have atom : Atoms D M P := by
    intro n m a i j x z f g s u v p q wf wg
    obtain ⟨_,_,_,d,b,t₁,t₂⟩ := t M sub u v p q
    exact c _ _ _ _ (y d s b t₁ t₂) wf wg P inc
  refine ⟨P,?_,.inl h,?_⟩
  · unfold R5TruthLogic.BinaryDef P; apply D1.or L.H.class_kp (pairs_def Q M l limit); exact D1.bounded (by kp_form)
  rintro a b n m wf wg (j|j)
  · exact pair_step forest atom (fun _ _ x => .inl x) wf wg j
  exact c _ _ _ _ j wf wg P inc

end
end R5TranslateLogic
