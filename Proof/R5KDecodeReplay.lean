import R5KDecodeEval

/-! 内部表的同一份改放同时重放所有有码模板的内部边和首差严格较早的端点边。 -/
set_option autoImplicit false
namespace R5KDecode
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA Second Function BoundedDef GapStudy.Separation
open R5KReflector R5KVector OmegaY.PTO.Sentence.Local
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {k n : Num V} {E u a r s f g p : U}
  (R : RawModel (Eliminate.relation H)) (D : Stage V H.height k.val)

variable [Nonempty U] [LinearOrder (X V E)] {e : Num V ≃ X V E}

/-- 将集合上的物理两点表读为未裁剪的正图。 -/
theorem positive (m : ModelOf numberTruth (Eliminate.relation H) (Reals V))
    (c : Chart H E e) (b : R5KPoints.Band D g p u) (h : Check.Succ V u E) :
    Positive R.M e (T D E g) := by
  have hi := b.bound
  have M := D.C.kp
  constructor
  · obtain ⟨d,_,z⟩ := top_code R.M e k
    obtain ⟨q,v⟩ := key_rep R D c hi h d
    rw [z] at v
    exact ⟨⟨p,(h _).mpr (.inl b.lt)⟩,⟨u,(h _).mpr (.inr rfl)⟩,q,v,b.seed q v.1⟩
  · rintro _ x y ⟨_,v,w⟩
    exact (c.lt _ _).mpr (b.shape (label D hi h y) v.1 (label D hi h x) w)
  · rintro d _ x y z ⟨_,v,w⟩
    obtain ⟨r,t⟩ := key_rep R D c hi h d
    exact ⟨r,t,b.weaken (label D hi h y) v.1 (label D hi h x) w t.1
      ((earlier_iff R D c hi h t v).mpr z)⟩
  rintro θ x y ⟨q,v,w⟩ n z mono low
  obtain ⟨f,d⟩ := place_graph R c M n z
  have pl := (place_iff R c M d y).mpr ⟨mono,low⟩
  have len : Mem V n.val D.C.omega := by rw [omega_eq D]; exact num H n
  obtain ⟨a,pl',fix,rep⟩ := b.reflect (label D hi h y) v.1 (label D hi h x) w len pl
  obtain ⟨z',d'⟩ := place_code R c M m (a:=x) (n:=n) pl'
  obtain ⟨mono',low'⟩ := (place_iff R c M d' x).mp pl'
  refine ⟨z',mono',(freeze_iff R c M d d' x).mp fix,low',?_⟩
  intro t ct
  obtain ⟨s,st⟩ := template_graph R M ct
  have tt := st.1
  rw [← omega_eq D] at tt
  constructor
  · intro i j l
    obtain ⟨r,rv,atom⟩ := (atom_iff R D hi h st d y g i (↑j)).mpr l
    apply (atom_iff R D hi h st d' x g i (↑j)).mp
    exact rep s tt _ (idx R i) _ (.inl (idx R j)) r rv atom
      (fun eq => (M.no_self _ (eq ▸ idx R j)).elim)
  intro i lt l
  obtain ⟨r,rv,atom⟩ := (atom_iff R D hi h st d y g i ⊤).mpr l
  apply (atom_iff R D hi h st d' x g i ⊤).mp
  have eq := (eval_iff R D hi h st d rv).mp atom.1
  exact rep s tt _ (idx R i) _ (.inr rfl) r rv atom
    (fun _ => (earlier_iff R D c hi h eq v).mpr lt)

end
end R5KDecode
