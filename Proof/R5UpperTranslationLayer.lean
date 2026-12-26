import R5UpperTranslationHead

/-! 在原 Layer 上读取同一程序。原行、已读前缀和公式码均有集合图。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5UpperTranslation
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperKB.Machine
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} (L : Layer V)

theorem model : ∃ (_ : LinearOrder (N L)) (_ : _root_.Zero (N L)), Nonempty (RawModel (E L)) := by
  letI : Nonempty (N L) := ⟨(K L).zero⟩
  have m := Bare.Reglue.arithmetic L.original
  obtain ⟨O,o,z,s,p,_⟩ := m.pa
  have h : Reals L.source (Reduct.read L.source L.H.natural) := ⟨_,fun _ e => e,rfl⟩
  obtain ⟨l,j,R,_⟩ := RawModel.of_raw O o z s p (m.ti_with h)
  exact ⟨l,j,⟨R⟩⟩

section
variable [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))

theorem accepted (h : N L) : Accepted L D h ↔ Check R h := by
  rw [← pass,Pass,(proj L R).1,(proj L R).2]; rfl

include R in
theorem order (i j : N L) : i < j ↔ Mem (inL V) i.val j.val := by
  have eq : E L lessIndex = BareRun.ltNum L.source := by rw [raw,BareRun.order]
  exact Iff.of_eq (congrFun (congrFun (R.less.symm.trans eq) i) j)

theorem prior {h i q : N L} (e : Prior R h i q) :
    ∃ j : N L, Mem (inL V) j.val i.val ∧ stmt R h j = q := by
  obtain ⟨j,s,v⟩ := e
  exact ⟨j,(order L R j i).mp s,v⟩

theorem accepted_rows {h : N L} (e : Accepted L D h) :
    stmt R h (top R h) = lastProg.val R ((K L).right h) ∧
    (∀ i : N L, Mem (inL V) i.val (R.S (top R h)).val → Row R h i (slot R h i)) ∧
    (∀ i : N L, Mem (inL V) i.val (top R h).val →
      cells R h (R.S i) = R.S (R.pair (slot R h i) (cells R h i))) := by
  have c := (accepted L R h).mp e
  rw [← (proj L R).2]
  exact ⟨c.last R,fun i a => c.step R ((order L R _ _).mpr a),
    fun i a => c.2.2.2.2.1 i ((order L R _ _).mpr a)⟩

def GraphOf (f : N L → N L) (g : Obj V) := ∀ i x : N L,
  Graph.Entry (inL V) g i.val x.val ↔ x = f i

theorem slice {f : Raw.Func} (p : Raw.PR f) (h : N L) :
    ∃ g, GraphOf L (fun i => f R (R.pair h i)) g := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨c,_,run⟩ := p
  obtain ⟨l,a⟩ := R5AdmissibleModel.graph L.original Raw.fstIndex
  obtain ⟨r,b⟩ := R5AdmissibleModel.graph L.original Raw.sndIndex
  obtain ⟨u,d⟩ := R5AdmissibleModel.graph L.original (Raw.runIndex c)
  let w := L.H.natural
  let Q := fun i x => ∃ z, Mem (inL V) z w ∧ Graph.Entry (inL V) l z h.val ∧
    Graph.Entry (inL V) r z i ∧ Graph.Entry (inL V) u z x
  obtain ⟨g,e⟩ := L.H.class_kp.relation w w (R:=Q) (D1.bounded (by unfold Q; kp_form))
  refine ⟨g,fun i x => ?_⟩
  have mi : Mem (inL V) i.val w := i.property
  have mx : Mem (inL V) x.val w := x.property
  rw [e,and_iff_right mi,and_iff_right mx]
  constructor
  · rintro ⟨z,m,hl,hr,k⟩
    let t : N L := ⟨z,m⟩
    have hl' := (R.fst_graph t h).mp ((a t h).mp hl)
    have hr' := (R.snd_graph t i).mp ((b t i).mp hr)
    have hx := (R.graph c t x).mp ((d t x).mp k)
    change x = f R (R.pair h i)
    rw [hl',hr',R.pair_unpair]
    exact R.functional _ _ _ _ hx (run R t)
  rintro rfl
  let t := R.pair h i
  exact ⟨_,t.property,(a t h).mpr ((R.fst_graph _ _).mpr (R.left_pair _ _).symm),
    (b t i).mpr ((R.snd_graph _ _).mpr (R.right_pair _ _).symm),
    (d t _).mpr ((R.graph _ _ _).mpr (run R t))⟩

theorem graphs (h : N L) : ∃ u v w, GraphOf L (slot R h) u ∧ GraphOf L (cells R h) v ∧
    GraphOf L (stmt R h) w := by
  obtain ⟨u,a⟩ := slice L R slotProg.pr h
  obtain ⟨v,b⟩ := slice L R prefixProg.pr h
  obtain ⟨w,c⟩ := slice L R slotProg.pr.left h
  exact ⟨u,v,w,a,b,c⟩

end

/-- 从原通过头取数值图和按实际隶属递减的规则。末句仍为原二类编码。 -/
theorem decode {h : N L} (a : Accepted L D h) :
    ∃ (_ : LinearOrder (N L)) (_ : _root_.Zero (N L)) (R : RawModel (E L)),
    ∃ u v w, GraphOf L (slot R h) u ∧ GraphOf L (cells R h) v ∧ GraphOf L (stmt R h) w ∧
      Check R h ∧ Graph.Entry (inL V) w (top R h).val (lastProg.val R ((K L).right h)).val ∧
      ∀ i p : N L, Mem (inL V) i.val (R.S (top R h)).val → Graph.Entry (inL V) u i.val p.val →
        Row R h i p := by
  obtain ⟨l,z,⟨R⟩⟩ := model L
  obtain ⟨u,v,w,b,c,d⟩ := graphs L R h
  have t := accepted_rows L R a
  refine ⟨l,z,R,u,v,w,b,c,d,(accepted L R h).mp a,(d _ _).mpr t.1.symm,?_⟩
  intro i p m e
  rw [(b _ _).mp e]
  exact t.2.1 i m

end
end R5UpperTranslation
