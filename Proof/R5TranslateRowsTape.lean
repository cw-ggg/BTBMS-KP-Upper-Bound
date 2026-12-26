import R5TranslateRowsCodes

/-! 在原 Layer 的集合域中分离元数图和公式图。译码图仅以 (p,n) 为键，
    不含头、行号、阶段、地址或任何在先证据。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5TranslateRows
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5AdmissibleSemantics
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} [LinearOrder (N L)]
    [_root_.Zero (N L)] (R : RawModel (E L)) (h C : N L)

abbrev Entry := Graph.Entry (inL V)

def Read (d T : Obj V) (p n : N L) (f : Obj V) :=
  Mem (inL V) f d ∧ Entry T (R.pair p n).val f

theorem gate_graph : ∃ g, ∀ z : N L, Entry g (R.pair h C).val z.val ↔ gate R h C z := by
  obtain ⟨c,_,test⟩ := pr_gate
  obtain ⟨g,t⟩ := R5AdmissibleModel.graph L.original (indexOf c)
  refine ⟨g,fun z => (t _ _).trans ((R.test _ _ _).trans ?_)⟩
  have e := test R (R.pair (R.pair h C) z)
  simp only [R.left_pair,R.right_pair] at e
  exact e

theorem arity_graph : ∃ A, ∀ k n : N L, Entry A k.val n.val ↔
    ∃ z, gate R h C z ∧ k = dest R C z ∧ n = R.right (R.right z) := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨g,t⟩ := gate_graph R h C
  obtain ⟨a,u⟩ := slice L R pr_dest C
  obtain ⟨b,v⟩ := slice L R Raw.PR.id.right.right.right C
  let w := L.H.natural
  let Q := fun k n => ∃ z, Mem (inL V) z w ∧ Entry g (R.pair h C).val z ∧ Entry a z k ∧ Entry b z n
  obtain ⟨A,e⟩ := L.H.class_kp.relation w w (R:=Q) (D1.bounded (by unfold Q Entry; kp_form))
  refine ⟨A,fun k n => ?_⟩
  unfold Entry
  rw [e,and_iff_right (show Mem (inL V) k.val w from k.property),
    and_iff_right (show Mem (inL V) n.val w from n.property)]
  have aux (z : N L) : Entry a z.val k.val ∧ Entry b z.val n.val ↔
      k = dest R C z ∧ n = R.right (R.right z) := by
    unfold Entry
    rw [u,v]
    simp only [R.left_pair,R.right_pair]
  constructor
  · rintro ⟨z,m,l,j⟩
    exact ⟨⟨z,m⟩,(t _).mp l,(aux _).mp j⟩
  rintro ⟨z,l,j⟩
  exact ⟨_,z.property,(t _).mpr l,(aux _).mpr j⟩

theorem line_graph (d T : Obj V) : ∃ B, ∀ (k : N L) (f : Obj V), Entry B k.val f ↔
    Mem (inL V) f d ∧ ∃ z, gate R h C z ∧ k = dest R C z ∧ Entry T (R.right z).val f := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨g,t⟩ := gate_graph R h C
  obtain ⟨a,u⟩ := slice L R pr_dest C
  obtain ⟨b,v⟩ := slice L R Raw.PR.id.right.right C
  let w := L.H.natural
  let Q := fun k f => ∃ z, Mem (inL V) z w ∧ Entry g (R.pair h C).val z ∧ Entry a z k ∧
    ∃ y, Mem (inL V) y w ∧ Entry b z y ∧ Entry T y f
  obtain ⟨B,e⟩ := L.H.class_kp.relation w d (R:=Q) (D1.bounded (by unfold Q Entry; kp_form))
  refine ⟨B,fun k f => ?_⟩
  unfold Entry
  rw [e,and_iff_right (show Mem (inL V) k.val w from k.property)]
  refine and_congr_right (fun _ => ?_)
  have pos (z : N L) : Entry a z.val k.val ↔ k = dest R C z := by
    unfold Entry
    rw [u]
    simp only [R.left_pair,R.right_pair]
  have key (z y : N L) : Entry b z.val y.val ↔ y = R.right z := by
    unfold Entry
    rw [v]
    simp only [R.right_pair]
  constructor
  · rintro ⟨z,m,l,j,y,s,p,r⟩
    let x : N L := ⟨z,m⟩
    have b' : (⟨y,s⟩ : N L) = R.right x := (key x _).mp p
    refine ⟨x,(t _).mp l,(pos x).mp j,?_⟩
    rw [← b']; exact r
  rintro ⟨z,l,j,r⟩
  exact ⟨_,z.property,(t _).mpr l,(pos z).mpr j,_,(R.right z).property,(key z _).mpr rfl,r⟩

def Rows (d T : Obj V) (k m f : Obj V) :=
  ∃ (i : N L) (a : ℕ) (p n : N L), Occurs R h i a p ∧ budget R C (rank R i a) n ∧
    k = (addr R C (rank R i a) n).val ∧ m = n.val ∧ Read R d T p n f

theorem tape (d T : Obj V) : ∃ P : Tape (Obj V), P.length = (limit R h C).val ∧ P.pool = d ∧
    ∀ k m f, P.At (inL V) L.H.natural k m f ↔ Rows R h C d T k m f := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨A,u⟩ := arity_graph R h C
  obtain ⟨B,v⟩ := line_graph R h C d T
  refine ⟨⟨d,A,B,(limit R h C).val⟩,rfl,rfl,fun k m f => ?_⟩
  constructor
  · rintro ⟨l,t,_,j,r⟩
    let x : N L := ⟨k,L.H.innerCore.ord.1 _ (limit R h C).property _ l⟩
    let y : N L := ⟨m,t⟩
    obtain ⟨z,⟨_,b⟩,e,s⟩ := (u x y).mp j
    obtain ⟨mf,w,⟨g,c⟩,q,a⟩ := (v x f).mp r
    have n := arity_unique R b c (e.symm.trans q)
    obtain ⟨b',a',o⟩ := (live_iff R).mp g
    refine ⟨_,b',_,R.right (R.right w),o,?_,?_,congrArg Subtype.val (s.trans n),mf,?_⟩
    · unfold tick at c
      rwa [a'] at c
    · unfold dest tick at q
      rw [a'] at q
      exact congrArg Subtype.val q
    rwa [R.pair_unpair]
  rintro ⟨i,a,p,n,o,b,rfl,rfl,mf,e⟩
  obtain ⟨g,j,r,s⟩ := pack_spec R o b
  refine ⟨(order L R _ _).mp (addr_bound R o b),n.property,mf,
    (u _ _).mpr ⟨_,g,j.symm,s.symm⟩,(v _ _).mpr ⟨mf,_,g,j.symm,?_⟩⟩
  rwa [r]

end
end R5TranslateRows
