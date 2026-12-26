import R5TranslateLogicTable
import R5TranslatePoolRows
import R5TranslateRowsLayout

/-! 从内部任意布尔子集取逆像，逐位赋值并沿受检子式归纳。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5TranslateLogic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef Parse
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5TranslatePool
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} [LinearOrder (N L)]
    [_root_.Zero (N L)] {R : RawModel (E L)} {D : AtomRule (inL V)}
    (Q : Diagram R D) {p n : N L} {A B f : Obj V} {σ : Env L}

theorem test_graph (R : RawModel (E L)) {P : ℕ → Prop} (a : Machine.Test P) :
    ∃ g, ∀ i j : N L, Graph.Entry (inL V) g i.val j.val ↔ Run R a (R.pair i j) := by
  obtain ⟨g,r⟩ := R5AdmissibleModel.graph L.original (indexOf a.code)
  exact ⟨g,fun i j => (r i j).trans (R.test _ _ _)⟩

theorem realize (h : Table R p) (s : Obj V) : ∃ l, l < bound R p ∧
    ∀ i, i < R.S p → (Bit R l i ↔ Mem (inL V) i.val s) := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨g,y⟩ := test_graph R bitT
  let P := fun k => ∃ l, Mem (inL V) l (bound R p).val ∧
    ∀ i, Mem (inL V) i k → (Graph.Entry (inL V) g l i ↔ Mem (inL V) i s)
  have eq (k : N L) : P k.val ↔ ∃ l, l < bound R p ∧
      ∀ i, i < k → (Bit R l i ↔ Mem (inL V) i.val s) := by
    constructor
    · rintro ⟨l,m,a⟩
      let z : N L := ⟨l,L.H.innerCore.ord.1 _ (bound R p).property _ m⟩
      exact ⟨z,(order L R _ _).mpr m,fun i u => (y z i).symm.trans (a _ ((order L R _ _).mp u))⟩
    rintro ⟨l,m,a⟩
    refine ⟨_,(order L R _ _).mp m,fun i u => ?_⟩
    let z : N L := ⟨i,L.H.innerCore.ord.1 _ k.property _ u⟩
    exact (y l z).trans (a z ((order L R _ _).mpr u))
  have d : Def (inL V) {id} (fun k => Mem (inL V) k L.H.natural →
      (Mem (inL V) k (R.S p).val ∨ k=(R.S p).val) → P k) := by unfold P; kp_form
  refine (eq _).mp (L.H.class_kp.induction (.small d) ?_ _ (R.S p).property (.inr rfl))
  intro k ih m a
  let t : N L := ⟨k,m⟩
  have le : t ≤ R.S p := a.elim (fun q => ((order L R t _).mpr q).le) (fun q => (Subtype.ext q).le)
  apply (eq t).mpr
  rcases R.cases_num t with z|⟨i,z⟩
  · rw [z]; exact ⟨_,h.2.1,fun j u => ((R.M.zero j).not_gt (R.z ▸ u)).elim⟩
  have lt : i < t := by rw [z,R.s]; exact R.M.lt_next _
  have mi := lt.trans_le le
  obtain ⟨l,u,b⟩ := (eq i).mp (ih _ ((order L R _ _).mp lt) i.property (.inl ((order L R _ _).mp mi)))
  obtain ⟨v,r,o,c,w,q,e,j⟩ := ((h.2.2 l u).2 i mi).1
  have aux {x} (a : x < bound R p) (y : Bit R x i ↔ Mem (inL V) i.val s)
      (g : ∀ k, k < i → (Bit R x k ↔ Bit R l k)) :
      ∃ l, l < bound R p ∧ ∀ i, i < t → (Bit R l i ↔ Mem (inL V) i.val s) := by
    refine ⟨x,a,fun k m => ?_⟩
    rw [z,R.s] at m
    rcases R.M.cleave m with u|rfl
    · exact (g k u).trans (b k u)
    exact y
  by_cases ma : Mem (inL V) i.val s
  · exact aux r (iff_of_true o ma) c
  exact aux q (iff_of_false e ma) j

theorem image_graph (v : Maps L n.val A B σ) : ∃ g, ∀ i : N L, ∀ f,
    Graph.Entry (inL V) g i.val f ↔ Q.I i n.val σ f := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨b,h⟩ := valid_set R
  let w := L.H.natural
  let P := fun i f => Mem (inL V) i b ∧ ∃ C, Mem (inL V) C L.c ∧
    ∃ E, Mem (inL V) E L.c ∧ AgreeOn (inL V) w A C ∧ AgreeOn (inL V) w B E ∧ Q.P.Hit Q.g i n.val C E f
  obtain ⟨g,t⟩ := L.H.class_kp.relation w Q.d (R:=P) (D1.bounded (by unfold P; kp_form))
  refine ⟨g,fun i f => ?_⟩
  rw [t]; constructor
  · rintro ⟨_,_,m,C,u,E,a,c,d,e⟩
    exact ⟨(h i).mp m,C,E,⟨v.fin,v.fst.move u c,v.snd.move a d⟩,e⟩
  rintro ⟨m,C,E,a,t⟩
  exact ⟨i.property,t.1,(h i).mpr m,C,a.fst.mem,E,a.snd.mem,v.fst.agree a.fst,v.snd.agree a.snd,t⟩

theorem taut (unique : Single D) (h : Table R p) (u : Q.I p n.val σ f) :
    R5TruthLogic.Taut (inL V) n.val f := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨A,B,m,_⟩ := u.2
  obtain ⟨x,syn⟩ := u.1
  obtain ⟨g,a⟩ := image_graph Q m
  let w := L.H.natural
  obtain ⟨b,z⟩ := L.H.class_kp.separate Q.d (P:=fun f => ∃ i, Mem (inL V) i w ∧
    Graph.Entry (inL V) g i f) (by kp_form)
  have mem {i f} (v : Q.I i n.val σ f) : Mem (inL V) f b :=
    (z _).mpr ⟨(Q.layout.child v).1,_,i.property,(a i _).mpr v⟩
  refine ⟨b,mem u,?_,?_⟩
  · intro v mv
    obtain ⟨_,i,m,t⟩ := (z _).mp mv
    exact Q.layout.well ((a ⟨i,m⟩ v).mp t)
  intro s _ bool
  obtain ⟨c,y⟩ := L.H.class_kp.separate w (P:=fun i => ∃ f, Mem (inL V) f s ∧
    Graph.Entry (inL V) g i f) (by kp_form)
  obtain ⟨l,ml,t⟩ := realize h c
  obtain ⟨r,d⟩ := test_graph R valueT
  let P := fun i => Mem (inL V) i (R.S p).val → ∀ f, Mem (inL V) f Q.d →
    Graph.Entry (inL V) g i f → (Graph.Entry (inL V) r l.val i ↔ Mem (inL V) f s)
  have e (i : N L) : P i.val ↔ i < R.S p → ∀ f, Q.I i n.val σ f → (Value R l i ↔ Mem (inL V) f s) := by
    unfold P Value
    rw [order L R,← d]
    exact ⟨fun b m f v => b m f (Q.layout.child v).1 ((a _ _).mpr v),
      fun b m f _ v => b m f ((a _ _).mp v)⟩
  have defP : Def (inL V) {id} P := by unfold P; kp_form
  have root : p < R.S p := by rw [R.s]; exact R.M.lt_next _
  refine ((e p).mp (R5TranslatePool.induction defP ?_ syn) root f u).mp (h.2.2 _ ml).1
  intro i j v ih
  apply (e i).mpr
  intro mi f o
  have b := ((h.2.2 l ml).2 i mi).2 v.1
  have sub (k) (l : R5UpperTranslation.Child R i k) := (e k).mp (ih k l) (l.1.trans mi)
  by_cases neg : R.left i = num R 3
  · have child := (R5TranslateRows.children v).1 neg
    obtain ⟨f',u',a'⟩ := Q.layout.neg o neg child
    exact (b.1 neg).trans ((not_congr (sub _ child _ a')).trans (bool.1 _ (mem o) _ (mem a') u').symm)
  by_cases both : R.left i = num R 4
  · obtain ⟨left,right⟩ := (R5TranslateRows.children v).2.1 both
    obtain ⟨_,_,_,l',p',u',a'⟩ := Q.layout.and o both left right
    exact (b.2.1 both).trans ((and_congr (sub _ left _ u') (sub _ right _ a')).trans
      (bool.2 _ (mem o) _ (mem u') _ (mem a') _ l' p').symm)
  refine (b.2.2 neg both).trans ((t _ mi).trans ((y _).trans ?_))
  constructor
  · rintro ⟨_,f',m',a'⟩
    exact Q.unique unique v ((a _ _).mp a') o ▸ m'
  exact fun m' => ⟨i.property,_,m',(a _ _).mpr o⟩

end
end R5TranslateLogic
