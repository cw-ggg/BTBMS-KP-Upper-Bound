import R5TranslateEndBuild
import R5TranslatePoolRows

/-! 在实际的集合语法池中按同一对槽图逐个生成节点。归纳假设保留槽图的
    指定代表，从而合取的两个子树能在同一参数下直接合并，不需要 Single。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateEnd
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy.ThreeSort.Arithmetic
open R5UpperTranslation R5UpperKB R5TranslatePool R5TranslatePool.Diagram
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {D : AtomRule (inL V)} (P : Diagram R D)
    {A : PositionAtom V} {u : ℕ → N L} {base n a b : Obj V} {σ : Env L} {x : N L}

def Supply (D : AtomRule (inL V)) (A : PositionAtom V) (base : Obj V) (u : ℕ → N L) :=
  ∀ k n i j, FiniteOrd (inL V) n → Sub (inL V) base n →
    Mem (inL V) i n → Mem (inL V) j n →
    ∃ f, Well (inL V) f n ∧ D.read n (u k).val i j f ∧ A n k i j f

theorem fill (s : Supply D A base u) (p : Formula) (fo : p.firstOrder)
    (w : Syntax R x (encode R u p)) (l : Sub (inL V) base n) (v : Maps L n a b σ) :
    ∃ f, P.At (encode R u p) n a b f ∧ RenderAt R A p n σ f := by
  let H := L.H.innerCore
  have tag (i j) : (num R i).val = P.P.num j ↔ i=j := (num_inj R).eq_iff
  induction p generalizing n a b σ with
  | eq i j =>
    obtain ⟨f,h,r⟩ := P.variable_atom v.fin v.fst v.fst (num R i) (num R j) 0 (.inl rfl)
    refine ⟨f,P.enter v h ?_,P.atom v.fin v.fst v.fst r⟩
    simpa [Diagram.Branch,Params.PoolBranch,encode,R.left_pair,R.right_pair,tag] using r
  | rel k i j =>
    obtain ⟨f,h,r,t⟩ := s k n _ _ v.fin l (v.fst.slot (num R i)) (v.fst.slot (num R j))
    have c : P.P.RelAtom n a (u k).val (R.pair (num R i) (num R j)).val f :=
      ⟨_,(num R i).property,(P.left _ _).mpr (R.left_pair _ _).symm,
        _,(num R j).property,(P.right _ _).mpr (R.right_pair _ _).symm,
        _,v.fst.slot _,v.fst.get v.fin _,_,v.fst.slot _,v.fst.get v.fin _,r⟩
    refine ⟨f,P.enter v h ?_,t⟩
    simpa [Diagram.Branch,Params.PoolBranch,encode,R.left_pair,R.right_pair,tag] using c
  | neg p ih =>
    have c := neg_child R w
    obtain ⟨g,j,t⟩ := ih fo (w.child R c) l v
    obtain ⟨f,r⟩ := P.tag 2 v.fin (P.pool.inside _ j.1)
    have e : P.P.Neg P.g (encode R u (.neg p)).val n a b (encode R u p).val f :=
      ⟨g,j.1,r,(encode R u p).property,(order L R _ _).mp c.1,j⟩
    refine ⟨f,P.enter v (kp_well_not H v.fin (P.node r) (P.well j)) ?_,g,P.node r,t⟩
    simpa [Diagram.Branch,Params.PoolBranch,encode,neg,R.left_pair,R.right_pair,tag] using e
  | and p q ih jh =>
    have c := and_child R w
    obtain ⟨g,j,t⟩ := ih fo.1 (w.child R c.1) l v
    obtain ⟨y,o,k⟩ := jh fo.2 (w.child R c.2) l v
    obtain ⟨z,m,h⟩ := L.checked_in_L.1.closed.pair _ _ (P.pool.inside _ j.1) (P.pool.inside _ o.1)
    obtain ⟨f,r⟩ := P.tag 3 v.fin m
    have e : P.P.Both P.g (encode R u (.and p q)).val n a b (encode R u p).val (encode R u q).val f :=
      ⟨z,m,r,g,j.1,y,o.1,h,⟨(encode R u p).property,(order L R _ _).mp c.1.1,j⟩,(encode R u q).property,(order L R _ _).mp c.2.1,o⟩
    refine ⟨f,P.enter v (kp_well_and H v.fin (P.node r) h (P.well j) (P.well o)) ?_,
      z,g,y,P.node r,h,t,k⟩
    simpa [Diagram.Branch,Params.PoolBranch,encode,R.left_pair,R.right_pair,tag] using e
  | ex i p ih =>
    have c := ex_child R w
    obtain ⟨m,j,fin⟩ := kp_finite_succ H v.fin
    obtain ⟨a',ma,z⟩ := swap L v.fst.mem (num R i) v.fin
    obtain ⟨g,y,t⟩ := ih fo (w.child R c) (fun _ t => (j _).mpr (.inl (l _ t)))
      (v.change j false _ ma z)
    obtain ⟨f,r⟩ := P.tag 4 v.fin (P.pool.inside _ y.1)
    have e : P.P.Bind false P.g (encode R u (.ex i p)).val n a b (num R i).val (encode R u p).val f :=
      ⟨m,fin _ L.H.same_numbers.1,j,a',ma,z,g,y.1,r,(encode R u p).property,(order L R _ _).mp c.1,y⟩
    refine ⟨f,P.enter v (kp_well_ex H v.fin (P.node r) j (P.well y)) ?_,m,g,P.node r,j,t⟩
    simpa [Diagram.Branch,Params.PoolBranch,encode,ex,R.left_pair,R.right_pair,tag] using e
  | mem | exSet => exact False.elim fo

end
end R5TranslateEnd
