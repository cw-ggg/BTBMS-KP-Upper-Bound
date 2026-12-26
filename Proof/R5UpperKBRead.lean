import R5UpperKBBranch
import R5AdmissibleRoot

/-! 同一 Layer 的数、配对、后继、实数与带证书的分支读回。 -/
set_option autoImplicit false
namespace R5UpperKB
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef
open OneY.PairPTO.ACA R5AdmissibleModel
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} (L : Layer V)

abbrev N := Num L.source
abbrev K := BareRun.kit (BareRun.canonical L.original)
abbrev E := Eliminate.relation L.original
abbrev Dict := Words (inL V) L.H.natural
abbrev C : Core (inL V) := ⟨L.H.class_kp,L.H.natural,L.H.same_numbers⟩

theorem raw : E L = KitEval.tests (K L) :=
  funext fun t => funext fun x => funext fun y =>
    propext (BareRun.correct (BareRun.canonical L.original) t x y)

theorem next (i j : N L) : E L Raw.succIndex i j ↔ j = (K L).S i := by
  rw [raw]; exact (BareRun.structureOf (BareRun.canonical L.original)).succ_graph _ _

theorem left (i j : N L) : E L Raw.fstIndex i j ↔ j = (K L).left i := by
  rw [raw]; exact (BareRun.structureOf (BareRun.canonical L.original)).fst_graph _ _

theorem right (i j : N L) : E L Raw.sndIndex i j ↔ j = (K L).right i := by
  rw [raw]; exact (BareRun.structureOf (BareRun.canonical L.original)).snd_graph _ _

theorem pos (i : N L) : Mem (inL V) i.val ((K L).S i).val :=
  (BareRun.discrete (BareRun.canonical L.original)).pos i

theorem zero_le (i : N L) : Upto (inL V) i.val (K L).zero.val := by
  by_cases e : i = (K L).zero
  · exact .inr (congrArg Subtype.val e.symm)
  exact .inl (((BareRun.discrete (BareRun.canonical L.original)).zero_lt i).mpr e)

variable {L} {f : Obj V} {T : Dict L}

theorem Stream.total (e : Stream (inL V) L.H.natural f) (i : N L) :
    ∃ a : N L, Graph.Entry (inL V) f i.val a.val := by
  obtain ⟨x,u,_⟩ := e.graph.2 i.val i.property
  exact ⟨⟨x,e.range _ _ u⟩,u⟩

def Stream.out (e : Stream (inL V) L.H.natural f) (i : N L) := (e.total i).choose

theorem Stream.eq (e : Stream (inL V) L.H.natural f) (i a : N L) :
    Graph.Entry (inL V) f i.val a.val ↔ a = e.out i :=
  ⟨fun u => Subtype.ext (e.graph.single u (e.total i).choose_spec),fun p => p.symm ▸ (e.total i).choose_spec⟩

def Stream.token (e : Stream (inL V) L.H.natural f) (i : N L) := e.out ((K L).S ((K L).S i))

/- 直接在 N 分离配对实数。`side` 取投影程序的真实索引。 -/
set_option maxHeartbeats 1000000 in
theorem Stream.code (e : Stream (inL V) L.H.natural f) (side : ℕ) :
    ∃ A, Reals L.source A ∧ ∀ i x : N L, Descent.At (E L) A i x ↔ E L side (e.token i) x := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨l,lp⟩ := R5AdmissibleModel.graph L.original Raw.fstIndex
  obtain ⟨r,rp⟩ := R5AdmissibleModel.graph L.original Raw.sndIndex
  obtain ⟨s,sp⟩ := R5AdmissibleModel.graph L.original Raw.succIndex
  obtain ⟨p,pp⟩ := R5AdmissibleModel.graph L.original side
  let w := L.H.natural
  let P := fun z => ∃ i, Mem (inL V) i w ∧ ∃ x, Mem (inL V) x w ∧
    ∃ j, Mem (inL V) j w ∧ ∃ k, Mem (inL V) k w ∧ ∃ a, Mem (inL V) a w ∧
    Graph.Entry (inL V) l z i ∧ Graph.Entry (inL V) r z x ∧
    Graph.Entry (inL V) s i j ∧ Graph.Entry (inL V) s j k ∧
    Graph.Entry (inL V) f k a ∧ Graph.Entry (inL V) p a x
  obtain ⟨b,h⟩ := L.H.class_kp.separate w (P:=P) (by unfold P; kp_form)
  refine ⟨Reduct.read L.source b,⟨b,fun _ m => ((h _).mp m).1,rfl⟩,?_⟩
  intro i x
  constructor
  · rintro ⟨z,m,u,v⟩
    obtain ⟨_,i',mi,x',mx,j,mj,k,mk,a,ma,q,t,o,n,d,g⟩ := (h _).mp m
    have eqi : (⟨i',mi⟩ : N L) = i := ((left L z _).mp ((lp z ⟨i',mi⟩).mp q)).trans ((left L _ _).mp u).symm
    have eqx : (⟨x',mx⟩ : N L) = x := ((right L z _).mp ((rp z ⟨x',mx⟩).mp t)).trans ((right L _ _).mp v).symm
    have eqj : (⟨j,mj⟩ : N L) = (K L).S i := ((next L _ _).mp ((sp ⟨i',mi⟩ ⟨j,mj⟩).mp o)).trans
      (congrArg (K L).S eqi)
    have eqk : (⟨k,mk⟩ : N L) = (K L).S ((K L).S i) := ((next L _ _).mp ((sp ⟨j,mj⟩ ⟨k,mk⟩).mp n)).trans
      (congrArg (K L).S eqj)
    have eqa : (⟨a,ma⟩ : N L) = e.token i := ((e.eq ⟨k,mk⟩ _).mp d).trans (congrArg e.out eqk)
    rw [← eqa,← eqx]
    exact (pp _ _).mp g
  intro t
  let z := (K L).pair i x
  let j := (K L).S i
  let k := (K L).S j
  have u := (left L z i).mpr ((BareRun.equations (BareRun.canonical L.original)).left_pair i x).symm
  have v := (right L z x).mpr ((BareRun.equations (BareRun.canonical L.original)).right_pair i x).symm
  exact ⟨z,(h _).mpr ⟨z.property,_,i.property,_,x.property,_,j.property,_,k.property,_,
    (e.token i).property,(lp _ _).mpr u,(rp _ _).mpr v,(sp i j).mpr ((next L i j).mpr rfl),
    (sp j k).mpr ((next L j k).mpr rfl),(e.eq k _).mpr rfl,(pp _ _).mpr t⟩,u,v⟩

/-- 只读单个有限节点的头和两相邻带证书的字母。起点后的第一对作为下降列第零项。 -/
structure Local (T : Dict L) (ok : N L → Prop) (cert : N L → N L → N L → N L → Prop) : Prop where
  head : ∀ (x : Obj V) (h : N L), Mem (inL V) x L.H.natural → Mem (inL V) x T.good →
    T.letter x (K L).zero.val = h.val → ok h
  step : ∀ (x : Obj V) (h i p q : N L), Mem (inL V) x L.H.natural → Mem (inL V) x T.good →
    T.letter x (K L).zero.val = h.val → T.letter x ((K L).S ((K L).S i)).val = p.val →
    T.letter x ((K L).S ((K L).S ((K L).S i))).val = q.val →
    cert h ((K L).left q) ((K L).left p) ((K L).right q)

variable {ok : N L → Prop} {cert : N L → N L → N L → N L → Prop}

theorem Branch.fixed (b : Branch T f) (v : Local T ok cert) :
    ok (b.out (K L).zero) ∧ ∀ i, cert (b.out (K L).zero) ((K L).left (b.token ((K L).S i)))
      ((K L).left (b.token i)) ((K L).right (b.token ((K L).S i))) := by
  have coord (i : N L) := b.initial ((K L).S i).val ((K L).S i).property
  have eq (x : Obj V) (i : N L) (p : Graph.Entry (inL V) f i.val (T.letter x i.val)) :
      T.letter x i.val = (b.out i).val := b.graph.single p (b.total i).choose_spec
  constructor
  · obtain ⟨x,m,a,t⟩ := coord (K L).zero
    exact v.head x _ m a (eq x _ (t _ (pos L _)))
  intro i
  let j := (K L).S ((K L).S i)
  let k := (K L).S j
  obtain ⟨x,m,a,t⟩ := coord k
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  have u := Words.numOrd (C L) (x:=((K L).S k).val) ((K L).S k).property
  have z : Mem (inL V) (K L).zero.val ((K L).S k).val := by
    rcases zero_le L k with h|h
    · exact u.1 _ (pos L k) _ h
    rw [h]; exact pos L k
  exact v.step x _ i _ _ m a (eq x _ (t _ z))
    (eq x j (t _ (u.1 _ (pos L k) _ (pos L j)))) (eq x k (t _ (pos L k)))

/-- `A` 记录原状态，`B` 记录同一位置的入边证书。两者都在 N。 -/
def Certified (L : Layer V) (cert : N L → N L → N L → N L → Prop)
    (h : N L) (A B : N L → Prop) :=
  Reals L.source A ∧ Reals L.source B ∧
  (∀ i, ∃! t, Descent.At (E L) B i t) ∧
  ∀ i, ∃ x, Descent.At (E L) A i x ∧ (∀ y, Descent.At (E L) A i y → x = y) ∧
    ∃ j y t, E L Raw.succIndex i j ∧ Descent.At (E L) A j y ∧
      Descent.At (E L) B j t ∧ cert h y x t

theorem Branch.readback (b : Branch T f) (v : Local T ok cert) :
    ∃ h, ok h ∧ ∃ A B, Certified L cert h A B := by
  obtain ⟨A,a,p⟩ := b.code Raw.fstIndex
  obtain ⟨B,c,q⟩ := b.code Raw.sndIndex
  obtain ⟨h,u⟩ := b.fixed v
  refine ⟨_,h,A,B,a,c,?_,?_⟩
  · intro i
    exact ⟨_,(q _ _).mpr ((right L _ _).mpr rfl),fun t e => (right L _ _).mp ((q _ t).mp e)⟩
  intro i
  exact ⟨_,(p _ _).mpr ((left L _ _).mpr rfl),
    fun y e => ((left L _ _).mp ((p _ y).mp e)).symm,_,_,_,(next L _ _).mpr rfl,
    (p _ _).mpr ((left L _ _).mpr rfl),(q _ _).mpr ((right L _ _).mpr rfl),u i⟩

theorem Certified.path {h : N L} {A B : N L → Prop} (a : Certified L cert h A B)
    {edge : N L → N L → Prop} (valid : ∀ y x t, cert h y x t → edge y x) :
    Descent.Path (E L) edge A := by
  intro i
  obtain ⟨x,p,e,j,y,t,s,k,_,v⟩ := a.2.2.2 i
  exact ⟨x,p,e,j,y,s,k,valid _ _ _ v⟩

end
end R5UpperKB
