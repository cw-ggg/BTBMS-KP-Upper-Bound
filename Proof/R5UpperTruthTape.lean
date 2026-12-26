import R5UpperTruthContext

/-! 在同一张行表读出指定良序叶和带实数见证的末句。 -/
set_option autoImplicit false
namespace R5UpperTruth.Frame.Context
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth Formula
open R5AdmissibleModel R5AdmissibleSemantics
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} {A : Frame L} {E : L.M}
  (K : A.Context E) {i f n : Obj V} {P : Tape (Obj V)}

/-- 等词自反和指定良序的叶类。高阶模式的句法另计。 -/
def Leaf (n f : Obj V) :=
  (∃j z, Mem (inL V) j n ∧ Node (inL V) f n 0 z ∧ Graph.Pair (inL V) z j j) ∨
  ((∀j, Mem (inL V) (K.σ (index j)) n) ∧ Build (inL V) n (K.σ ∘ index) order f)

theorem leaf (h : K.Leaf n f) (wf : Well (inL V) f n) :
    TrueLine (inL V) A.c A.d A.t K.v n f := by
  intro v mv sub fit
  have len := (fits_iff A.row mv).mp fit
  rcases h with ⟨j,z,m,e,k⟩|⟨slots,b⟩
  · obtain ⟨x,r,_⟩ := len.2 _ m
    exact (node_iff L.H.innerCore A.row e wf mv fit).mpr ((atom_iff false k len r r).mpr rfl)
  exact ((interpret L.H.innerCore A.row b wf.root.1 slots).2 v mv len (K.ρ ∘ index)
    (fun j => sub.move (K.fit (index j)))).mpr K.order_true

theorem has_leaf : ∃f, K.Leaf K.n f ∧ Well (inL V) f K.n := by
  obtain ⟨f,h⟩ := build L.H.innerCore order_matrix K.fin (K.σ ∘ index)
  have s (j) := K.slots (index j)
  exact ⟨f,.inr ⟨s,h⟩,(interpret L.H.innerCore A.row h K.fin s).1⟩

def End (f : Obj V) := ∃q r m, Node (inL V) f K.n 2 q ∧ Node (inL V) q K.n 4 r ∧
  Check.Succ (inL V) K.n m ∧ Build (inL V) m (update K.σ 5 K.n) body r

theorem has_end : ∃f, K.End f ∧ Well (inL V) f K.n := by
  let H := L.H.innerCore
  obtain ⟨m,s,fin⟩ := kp_finite_succ H K.fin
  obtain ⟨r,b⟩ := build H body_matrix fin (update K.σ 5 K.n)
  obtain ⟨q,e⟩ := kp_node_exists H K.n 4 r
  obtain ⟨f,h⟩ := kp_node_exists H K.n 2 q
  have w := (interpret H A.row b fin (next_slots s K.slots 5)).1
  exact ⟨f,⟨q,r,m,h,e,s,b⟩,kp_well_not H K.fin h (kp_well_ex H K.fin e s w)⟩

def Describes (X : Obj V) := Trace (inL V) L.H.natural K.l.val K.r.val E.val X

theorem reads {m r X w : Obj V} (s : Check.Succ (inL V) K.n m)
    (b : Build (inL V) m (update K.σ 5 K.n) body r) (real : Mem (inL V) X A.B.D.val)
    (mw : Mem (inL V) w A.d) (ap : Val.Append (inL V) K.v X w) :
    Graph.Entry (inL V) A.t r w ↔ K.Describes X := by
  let H := L.H.innerCore
  obtain ⟨j,h,k⟩ := kp_finite_succ H K.fin
  obtain rfl : j=m := H.ext _ _ (fun z => (h z).trans (s z).symm)
  let x : A.C := ⟨X,A.trans _ (A.inside A.B.D) _ real⟩
  have e := interpret H A.row b k (next_slots s K.slots 5)
  rw [e.2 w mw (kp_push_length H A.row mw K.len s ap) _ (K.fit.kp_next H 5 x K.len ap),
    EdgeCode.Sat,body_real]
  simp (disch:=decide) only [update_self,update_of_ne]
  refine (and_iff_right ?_).trans ((trace_iff A.passage _ _ _ _ _).trans ?_)
  · change Mem (inL V) X (K.ρ 1).val
    rw [K.reals]; exact real
  · change Trace (inL V) (K.ρ 0).val (K.ρ 2).val (K.ρ 3).val (K.ρ 4).val X ↔ _
    rw [K.numbers,K.first,K.second,K.edge]; rfl

theorem sound (check : P.Checked (inL V) L.H.natural K.Leaf) (line : P.At (inL V) L.H.natural i n f) :
    TrueLine (inL V) A.c A.d A.t K.v n f := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  exact R5AdmissibleSemantics.sound L.H.innerCore A.row check (fun _ _ => K.leaf) line

/-- 可扩展叶类。额外叶的有效性单独列出。 -/
theorem reject {Extra : Obj V → Obj V → Prop}
    (check : P.Checked (inL V) L.H.natural (fun n f => K.Leaf n f ∨ Extra n f))
    (more : ∀n f, Extra n f → Well (inL V) f n → TrueLine (inL V) A.c A.d A.t K.v n f)
    (line : P.At (inL V) L.H.natural i K.n f) (last : K.End f) :
    ¬∃X, Mem (inL V) X A.B.D.val ∧ K.Describes X := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨q,r,m,h,e,s,b⟩ := last
  exact no_descent L.H.innerCore A.row check
    (fun n f u w => u.elim (fun l => K.leaf l w) (fun l => more n f l w)) line h e
    K.mv (fun _ u => u) ((fits_iff A.row K.mv).mpr K.len) (A.trans _ (A.inside A.B.D))
    K.Describes (fun _ u t _ v a => (K.reads s b u v a).mpr t)

def Proof := ∃ P : Tape (Obj V), ∃ i f, P.Checked (inL V) L.H.natural K.Leaf ∧
  P.At (inL V) L.H.natural i K.n f ∧ K.End f

theorem no_trace (pr : K.Proof) : ¬∃X, Mem (inL V) X A.B.D.val ∧ K.Describes X := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨P,i,f,check,line,q,r,m,h,e,s,b⟩ := pr
  exact no_descent L.H.innerCore A.row check (fun _ _ => K.leaf) line h e
    K.mv (fun _ u => u) ((fits_iff A.row K.mv).mpr K.len) (A.trans _ (A.inside A.B.D))
    K.Describes (fun _ u t _ v a => (K.reads s b u v a).mpr t)

theorem no_fall {D : Obj V} (sub : Sub (inL V) D L.H.natural) (pr : K.Proof) :
    ¬∃g, Fall (inL V) L.H.natural D E.val g := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  rintro ⟨g,h⟩
  obtain ⟨X,m,t⟩ := encode L.H.innerCore (A.pairing K.proj) sub h
  exact K.no_trace pr ⟨X,(A.shared _).mpr m,t⟩

end
end R5UpperTruth.Frame.Context
