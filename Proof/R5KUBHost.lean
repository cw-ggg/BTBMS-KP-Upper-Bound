import R5KUBExact

/-! 模型的校准只要求标准真降列在内部有解，再加一个固定宿主上的内部反例。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace R5KUB
open OneY.PairPTO OneY.PairPTO.ACA Calibration Geo Second R5KFullRoute Ordinal
open OmegaY.PTO.Gap Thin Reduct GapStudy.Separation
open R5KUniformSource (host height)
open scoped Classical

variable {U : Type} {V : Relation U} {H : HeadData V} {k b : ℕ}

def Faithful {U : Type} {V : Relation U} (H : HeadData V) : Prop := Scene V H ∧
  ∀ i, (∃ g : ℕ → ℕ, ∀ n, standard i (g (n+1)) (g n)) → ¬Claim H i

theorem Universal.faithful (m : Universal H) : Faithful H := by
  refine ⟨m.1,?_⟩
  rintro k ⟨_,h⟩
  exact m.2 k (tall_of_chain h)

theorem Faithful.pull (m : Faithful H) (d : PrimrecRel (standard b))
    {f : ℕ → ℕ} (h : ∀ i j, standard k i j → standard b (f i) (f j))
    (p : Claim H b) : Claim H k := by
  letI : Nonempty U := ⟨H.omega⟩
  obtain ⟨_,g⟩ := Bare.named H
  letI : Nonempty (Num V) := g.frame.sorts.num
  obtain ⟨i,e⟩ := standard_names (Extend k b) (effective k d).computablePred.to_re
  apply transfer m.1.2 e (m.2 i _) p
  rw [e]
  have code (n : ℕ) : ∃ x, R5KClosure.len x = n ∧ ∀ i < n, R5KClosure.digit x i = f i := by
    let R := RawModel.standardModel
    obtain ⟨z,u⟩ := R.M.collect (f:=f) trivial n
    refine ⟨R.pair n z,R.left_pair _ _,fun i v => ?_⟩
    change R.lookup (R.pair (R.right (R.pair n z)) i) = _
    rw [R.right_pair,R.get,u i v]
  choose q l u using code
  refine ⟨q,fun n => ⟨by rw [l,l]; omega,?_,?_⟩⟩
  · rw [l]; exact fun i v => (u _ _ (by omega)).trans (u _ _ v).symm
  rw [l]
  intro x a y c
  rw [u _ _ a,u _ _ c]
  exact or_iff_not_imp_left.mpr fun t => h x y ⟨_,not_not.mp t⟩

theorem Faithful.low (m : Faithful H) (s : Small (standard k)) : Claim H k := by
  obtain ⟨_,d,u,_,r⟩ := target s
  exact m.pull d r (u H m.1)

abbrev edges (Q : Declared.Order) := Descent.restrict standard Q.dom Q.rel

def edgeCode (Q : Declared.Order) := (standard_names (edges Q) Q.edge_dec.to_re).choose

theorem edge_eq (Q : Declared.Order) : standard (edgeCode Q) = edges Q :=
  (standard_names (edges Q) Q.edge_dec.to_re).choose_spec

theorem ranked (Q : Declared.Order) : Small (edges Q) ↔ Q.otp < κ := by
  letI := Q.wo
  constructor
  · rintro ⟨a,l,f,q,d⟩
    have bound (x : Row Q) : typein (Prior Q) x ≤ f x.val := by
      induction x using Q.wo.wf.induction with
      | h x ih =>
        refine le_of_forall_lt fun b h => ?_
        obtain ⟨y,e⟩ := typein_surj (Prior Q) (h.trans (typein_lt_type _ _))
        have p := (typein_lt_typein _).mp (e.trans_lt h)
        exact (e.symm.trans_le (ih _ p)).trans_lt (d _ _ ⟨y.property,x.property,p⟩)
    apply lt_of_le_of_lt _ l
    apply le_of_forall_lt
    intro b h
    obtain ⟨x,rfl⟩ := typein_surj (Prior Q) h
    exact (bound x).trans_lt (q _)
  intro l
  let f (i) := if h : inside Q i then typein (Prior Q) ⟨i,h⟩ else (0 : O)
  refine ⟨epsilonAbove Q.otp,R5KClosure.jump l,f,fun i => ?_,?_⟩
  · unfold f; split
    · exact (typein_lt_type _ _).trans (epsilonAbove_lt _)
    exact zero_le.trans_lt (epsilonAbove_lt _)
  rintro i j ⟨p,q,e⟩
  rw [show f i = _ from dif_pos p,show f j = _ from dif_pos q]
  exact (typein_lt_typein _).mpr e

theorem fast {T : Presentation} (h : NoSearch T.index) : PrimrecRel (standard (indexOf T.index)) := by
  obtain ⟨f,p,r⟩ := GapStudy.History.eval_pr T.index h
  apply (Primrec.eq.comp ((Primrec.nat_iff.mpr p).comp (Primrec₂.natPair.comp Primrec.fst Primrec.snd))
    (Primrec.const 1)).of_eq
  intro z; rw [Raw.standard_test_code,r,Part.mem_some_iff]
  exact eq_comm

theorem force_host {T : Presentation} (l : κ ≤ T.otp) :
    ∃ f : ℕ → ℕ, ∀ i j, standard (edgeCode host) i j → standard (indexOf T.index) (f i) (f j) := by
  letI := T.wo
  letI := host.wo
  obtain ⟨g⟩ : Nonempty (Prior host ↪r T.lt) := type_le_iff'.mp (height.le.trans l)
  refine ⟨fun i => if h : Descent.inside standard host.dom i then g ⟨i,h⟩ else 0,?_⟩
  rw [standard_order,edge_eq]
  rintro i j ⟨p,q,e⟩
  simp only [dif_pos p,dif_pos q]
  exact g.map_rel_iff.mpr e

theorem calibrate : Universal H ↔ Faithful H ∧ ¬Claim H (edgeCode host) := by
  constructor
  · intro m
    refine ⟨m.faithful,?_⟩
    rw [m.read,edge_eq,ranked,R5KUniformSource.height]
    exact lt_irrefl _
  rintro ⟨m,d⟩
  letI : Nonempty U := ⟨H.omega⟩
  obtain ⟨_,g⟩ := Bare.named H
  letI : Nonempty (Num V) := g.frame.sorts.num
  refine ⟨m.1,?_⟩
  intro i h u
  obtain ⟨j,e⟩ := standard_names (timed i) (timed_pr i).computablePred.to_re
  have t : PrimrecRel (standard j) := e.symm ▸ timed_pr i
  obtain ⟨T,ns,l,a⟩ := external (e.symm ▸ h.timed) t
  obtain ⟨_,v⟩ := force_host l
  exact d (m.pull (fast ns) v (a m.1.2 (pull m.1.2 (R5KClosure.left_pr Primrec.id)
    (fun x y z => ⟨_,show timed i x y from e ▸ z⟩) u)))

end R5KUB
