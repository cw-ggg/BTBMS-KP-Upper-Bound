import R5TranslateLogicGrow

/-! 用内部状态 z=(e,p) 取得两边的原码、有效性及两类变量对应。 -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5TranslateLogic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef Parse
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5TranslatePool
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} [LinearOrder (N L)]
    [_root_.Zero (N L)] {R : RawModel (E L)} {D : AtomRule (inL V)} (Q : Diagram R D)
    (M : Mode (inL V)) {n m A B C H f g : Obj V} {σ τ : Env L} {p e : N L}

theorem binary (R : RawModel (E L)) {P : Raw.Pred} (a : Raw.PRPred P) :
    ∃ g, ∀ i j : N L, Graph.Entry (inL V) g i.val j.val ↔ P R (R.pair i j) := by
  obtain ⟨k,_,v⟩ := a
  obtain ⟨g,t⟩ := R5AdmissibleModel.graph L.original (indexOf k)
  exact ⟨g,fun i j => (t _ _).trans ((R.test _ _ _).trans (v R _))⟩

def Agree (e p : N L) (σ τ : Env L) := ∀ s i j, Use R s e p i j → M.Slots (σ s i) (τ s j)

def Compare (Y z A C : Obj V) :=
  let w := L.H.natural
  ∀ t, Mem (inL V) t w → Graph.Entry (inL V) Y z t →
    ∀ i, Mem (inL V) i w → Graph.Entry (inL V) Q.l t i →
    ∀ j, Mem (inL V) j w → Graph.Entry (inL V) Q.r t j →
    ∀ a, Mem (inL V) a w → Graph.Entry (inL V) A i a →
    ∀ b, Mem (inL V) b w → Graph.Entry (inL V) C j b → M.Slots a b

def Uses (s : Bool) (Y : Obj V) := ∀ z t : N L, Graph.Entry (inL V) Y z.val t.val ↔
  Use R s (R.left z) (R.right z) (R.left t) (R.right t)

theorem compare_iff {z : N L} {s : Bool} {Y : Obj V} (hy : Uses (R:=R) s Y)
    (a : Codes L n A (σ s)) (b : Codes L m C (τ s)) (u : FiniteOrd (inL V) n) (v : FiniteOrd (inL V) m) :
    Compare Q M Y z.val A C ↔ ∀ i j, Use R s (R.left z) (R.right z) i j → M.Slots (σ s i) (τ s j) := by
  constructor
  · intro d i j k
    have p := (R.left_pair i j).symm
    have q := (R.right_pair i j).symm
    exact d _ (R.pair i j).property ((hy _ _).mpr (by rw [← p,← q]; exact k)) _ i.property
      ((Q.left _ _).mpr p) _ j.property ((Q.right _ _).mpr q) _ (small L u (a.slot i))
      (a.get u i) _ (small L v (b.slot j)) (b.get v j)
  intro d t mt r i mi y j mj w x mx h l ml e
  obtain rfl := (a.entry ⟨i,mi⟩ _ mx).mp h
  obtain rfl := (b.entry ⟨j,mj⟩ _ ml).mp e
  rw [(Q.left ⟨t,mt⟩ ⟨i,mi⟩).mp y,(Q.right ⟨t,mt⟩ ⟨j,mj⟩).mp w]
  exact d _ _ ((hy z ⟨t,mt⟩).mp r)

def Pairs (l limit : N L) (f g : Obj V) := ∃ e p, p < limit ∧ Live R l e p ∧
  ∃ n m σ τ, M.Scale n m ∧ Q.I p n σ f ∧ Q.I (target R e) m τ g ∧ Agree (R:=R) M e p σ τ

def Internal (l limit test ty valid Y Z f g : Obj V) :=
  let w := L.H.natural
  ∃ z, Mem (inL V) z w ∧ Graph.Entry (inL V) test l z ∧
    ∃ p, Mem (inL V) p w ∧ Graph.Entry (inL V) Q.r z p ∧ Mem (inL V) p limit ∧ Mem (inL V) p valid ∧
    ∃ q, Mem (inL V) q w ∧ Graph.Entry (inL V) ty z q ∧ Mem (inL V) q valid ∧
    ∃ n, Mem (inL V) n w ∧ ∃ m, Mem (inL V) m w ∧ M.Scale n m ∧
    ∃ A, Mem (inL V) A L.c ∧ ∃ B, Mem (inL V) B L.c ∧ ∃ C, Mem (inL V) C L.c ∧
    ∃ E, Mem (inL V) E L.c ∧ Bundle Q.P Q.g p n A B f ∧ Bundle Q.P Q.g q m C E g ∧
    Compare Q M Y z A C ∧ Compare Q M Z z B E

theorem recoverMaps {p : Obj V} (mn : Mem (inL V) n L.H.natural) (ma : Mem (inL V) A L.c)
    (mb : Mem (inL V) B L.c) (b : Bundle Q.P Q.g p n A B f) : ∃ σ, Maps L n A B σ := by
  obtain ⟨a,u⟩ := recover L ma b.1
  obtain ⟨c,v⟩ := recover L mb b.2.1
  exact ⟨fun s => if s then c else a,fun z t => L.H.same_numbers.2 z t _ mn,u,v⟩

theorem pairs_def (l limit : N L) : R5TruthLogic.BinaryDef (inL V) (Pairs Q M l limit) := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨test,r⟩ := binary R (pr_live Raw.PR.id.left Raw.PR.id.right.left Raw.PR.id.right.right)
  simp only [R.left_pair,R.right_pair] at r
  obtain ⟨ty,y⟩ := slice L R Raw.PR.id.right.left.right.right R.zero
  simp only [R.right_pair] at y
  obtain ⟨valid,v⟩ := valid_set R
  have tables (s : Bool) : ∃ Y, Uses (R:=R) s Y := by
    obtain ⟨Y,j⟩ := binary R (pr_use s Raw.PR.id.left.left Raw.PR.id.left.right
      Raw.PR.id.right.left Raw.PR.id.right.right)
    exact ⟨Y,by simpa only [Uses,R.left_pair,R.right_pair] using j⟩
  obtain ⟨Y,hy⟩ := tables false
  obtain ⟨Z,hz⟩ := tables true
  have d : Def (inL V) (up {id} id) (fun z : Obj V × Obj V =>
      Internal Q M l.val limit.val test ty valid Y Z z.1 z.2) := by
    simp only [Internal,Compare]
    kp_form
  apply D1.bounded
  apply d.congr
  rintro ⟨f,g⟩
  constructor
  · rintro ⟨z,mz,t,p,mp,h,b,c,q,mq,k,j,n,mn,m,mm,s,A,ma,B,mb,C,mc,E,me,a,o,i,w⟩
    let x : N L := ⟨z,mz⟩
    obtain ⟨σ,u⟩ := recoverMaps Q mn ma mb a
    obtain ⟨τ,v'⟩ := recoverMaps Q mm mc me o
    have t₁ := (compare_iff Q M (z:=x) hy (σ:=σ) (τ:=τ) u.fst v'.fst u.fin v'.fin).mp i
    have t₂ := (compare_iff Q M (z:=x) hz (σ:=σ) (τ:=τ) u.snd v'.snd u.fin v'.fin).mp w
    have eq := (Q.right x ⟨p,mp⟩).mp h
    have eq' : (⟨q,mq⟩ : N L) = R.right (R.right (R.left x)) := (y x ⟨q,mq⟩).mp k
    refine ⟨_,_,?_,(r l x).mp t,n,m,σ,τ,s,?_,?_,?_⟩
    · rw [← eq]; exact (order L R _ _).mpr b
    · rw [← eq]; exact ⟨(v _).mp c,A,B,u,a.2.2⟩
    · unfold target; rw [← eq']; exact ⟨(v _).mp j,C,E,v',o.2.2⟩
    rintro (_|_)
    · exact t₁
    exact t₂
  rintro ⟨e,p,b,t,n,m,σ,τ,s,⟨c,A,B,u,a⟩,⟨j,C,E,v',o⟩,k⟩
  let x := R.pair e p
  refine ⟨_,x.property,(r _ _).mpr ?_,_,p.property,(Q.right x _).mpr (R.right_pair _ _).symm,
    (order L R _ _).mp b,(v _).mpr c,_,(target R e).property,(y _ _).mpr ?_,(v _).mpr j,
    _,u.fin _ L.H.same_numbers.1,_,v'.fin _ L.H.same_numbers.1,s,_,u.fst.mem,_,u.snd.mem,_,v'.fst.mem,
    _,v'.snd.mem,⟨u.fst.total u.fin,u.snd.total u.fin,a⟩,⟨v'.fst.total v'.fin,v'.snd.total v'.fin,o⟩,
    (compare_iff Q M (z:=x) hy (σ:=σ) (τ:=τ) u.fst v'.fst u.fin v'.fin).mpr ?_,
    (compare_iff Q M (z:=x) hz (σ:=σ) (τ:=τ) u.snd v'.snd u.fin v'.fin).mpr ?_⟩
  all_goals simp only [x,R.left_pair,R.right_pair]; first | exact t | exact k _ | rfl

end
end R5TranslateLogic
