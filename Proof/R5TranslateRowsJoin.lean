import R5TranslateRowsAppend

/-! 真正追加全称化、蕴涵叶、MP 三行。末句可与原译本具有不同的外层构造子。 -/
set_option autoImplicit false
namespace R5TranslateRows
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Parse Truth R5AdmissibleSemantics
variable {U : Type} {V : Relation U} (H : Core V)
    {P : Tape U} {A : U → U → Prop} {i n m f g q t : U}

include H in
theorem make_gen (s : Check.Succ V n m) (q : U) : ∃ g, Gen V n g m q := by
  obtain ⟨x,u⟩ := kp_node_exists H m 2 q
  obtain ⟨y,v⟩ := kp_node_exists H n 4 x
  obtain ⟨g,w⟩ := kp_node_exists H n 2 y
  exact ⟨g,y,x,w,v,s,u⟩

include H in
theorem gen_well (gn : Gen V n g m q) (fn : FiniteOrd V n) (wq : Well V q m) :
    Well V g n := by
  obtain ⟨x,y,h,k,s,t⟩ := gn
  have a : R5TruthLogic.All V n m none g q := ⟨x,y,h,⟨s,y,k,rfl⟩,t⟩
  exact a.well H fn wq

/-- 在 Q、S、T 中保留所有旧行，三条新行的地址分别是 P、Q、S 的原长度。 -/
theorem join [Nonempty U] (ok : P.Checked V H.omega A) (atQ : P.At V H.omega i m q)
    (wf : Well V f n) (gn : Gen V n g m q) (im : Imp V n t g f) (leaf : A n t) :
    ∃ Q S T, Adds V H.omega P Q n g ∧ Adds V H.omega Q S n t ∧ Adds V H.omega S T n f ∧
      T.Checked V H.omega A ∧ T.At V H.omega S.length n f := by
  have mn := wf.root.1 _ H.least.1
  have wg := gen_well H gn wf.root.1 (ok.2 _ _ _ atQ).1
  have wt := imp_build H im wg wf
  obtain ⟨Q,a⟩ := extend H ok.1 mn g
  have cq := a.checked (H:=H) ok wg (.inr (.inr ⟨_,_,_,atQ,gn⟩))
  obtain ⟨S,b⟩ := extend H cq.1 mn t
  have cs := b.checked (H:=H) cq wt (.inl leaf)
  obtain ⟨T,c⟩ := extend H cs.1 mn f
  have ct := c.checked (H:=H) cs wf (.inr (.inl ⟨_,_,_,_,b.old a.last,b.last,im⟩))
  exact ⟨Q,S,T,a,b,c,ct,c.last⟩

end R5TranslateRows
