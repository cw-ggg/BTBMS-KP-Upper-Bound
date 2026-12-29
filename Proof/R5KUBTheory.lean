import R5KUBHost

/-! 只加入标准成立的算术事实和真有降列的断言。此理论的定义不引用 κ。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace R5KUB
open OneY.PairPTO OneY.PairPTO.ACA Calibration Geo Second Transfer R5KFullRoute Ordinal
open OmegaY.PTO.Gap Thin Reduct GapStudy.Separation
open R5KUniformSource (host)
open scoped Classical

variable {U : Type} {V : Relation U} {H : HeadData V} {k : ℕ}

def truth := background ∪ reject '' {k | ∃ g : ℕ → ℕ, ∀ n, standard k (g (n+1)) (g n)}

theorem truth_first : ∀ p ∈ truth, Formula.firstOrder p := by
  rintro _ ((e|⟨p,_,rfl⟩)|⟨i,_,rfl⟩)
  · exact Schema.marked_first e
  · exact Bare.ax_pure p
  · exact Bare.ax_pure _

theorem true_model [Nonempty U] (H : HeadData V) : Schema.Models V truth ↔ Faithful H := by
  constructor
  · intro t
    exact ⟨(scene_iff H).mpr (fun p h => t p (.inl h)),fun i h => (reject_iff H i).mp
      (t _ (.inr ⟨i,h,rfl⟩))⟩
  rintro ⟨m,u⟩ p (l|⟨i,h,rfl⟩)
  · exact (scene_iff H).mp m _ l
  exact (reject_iff H i).mpr (u i h)

theorem head [Nonempty U] (a : Schema.Models V truth) : ∃ H : HeadData V, Faithful H := by
  have m : Schema.Models V Schema.Marked := fun p l => a p (.inl (.inl l))
  obtain ⟨M,_⟩ := (Bare.plus_models 1).mp (Schema.blocks m 0)
  exact ⟨M.toHeadData,(true_model _).mp a⟩

theorem true_induction (k : ℕ) : Derives (Readback.thin ∅) truth (Bare.ax (inductionOn k)) ↔
    Small (standard k) := by
  rw [Schema.proof truth_first (Bare.ax_pure _)]
  constructor
  · intro p
    obtain ⟨U,V,H,m⟩ := universal
    letI : Nonempty U := ⟨H.omega⟩
    obtain ⟨_,g⟩ := Bare.named H
    letI : Nonempty (Num V) := g.frame.sorts.num
    have t := (Bare.valid_translation H _).mp (p V ((true_model H).mpr m.faithful))
    obtain ⟨P,a⟩ := m.1.2.existsSet
    exact (m.read k).mp ((real_inductionOn ..).mp
      (t (fun _ => Classical.arbitrary _) (fun _ => P) (fun _ => a)))
  intro l X _ W h
  obtain ⟨J,m⟩ := head h
  exact (Bare.valid_translation J _).mpr (induction_valid (m.low l))

variable {N : Type} {W : ℕ → N → N → Prop} {Y : N → Prop}

theorem restricted (t : Transfer standard W Y) (Q : Declared.Order) :
    W (edgeCode Q) = Descent.restrict W Q.dom Q.rel := by
  funext x y
  apply propext
  let f := Thin.iffF (.rel (edgeCode Q) 0 1) (Descent.edge Q.dom Q.rel 0 1)
  have fo : f.firstOrder := by
    have a (i : ℕ) : (Descent.domain Q.dom i).firstOrder := by cases Q.dom <;> trivial
    simp [f,Thin.iffF,Descent.edge,Formula.imp,Formula.firstOrder,a]
  have q : numberTruth f := by
    refine ⟨fo,fun ρ => ?_⟩
    apply (Formula.forget_real _ fo standard (fun _ => True) (fun _ => False) ρ (fun _ _ => False)).mp
    unfold f
    rw [Thin.real_iffF,Formula.Real,Descent.edge_real,edge_eq]
  have u := number_valid (D:=fun _ => True) t q (Function.update (fun _ => x) 1 y)
    (fun _ _ => False) (fun _ => trivial)
  simpa only [f,Thin.real_iffF,Formula.Real,Descent.edge_real,Function.update_self,
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)] using u

/-- 真算术只用于传递线序律。 -/
theorem linear [Nonempty N] (t : Transfer standard W Y) (T : Presentation) :
    IsStrictTotalOrder N (W (indexOf T.index)) := by
  letI := T.wo
  let i := indexOf T.index
  have L : IsStrictTotalOrder ℕ (standard i) := by rw [standard_order]; infer_instance
  have a := t.truth (all' 0 (Fml.rel i 0 0).neg) (by simp [all',Fml.Pure]) (by
    simp [real_all,Fml.Real]; exact L.irrefl) (fun _ => Classical.arbitrary N)
  have b := t.truth (all' 0 (all' 1 (all' 2 (arr (.rel i 0 1)
      (arr (.rel i 1 2) (.rel i 0 2)))))) (by simp [all',arr,Fml.Pure]) (by
    simp [real_all,Fml.Real,real_arr]; exact L.trans) (fun _ => Classical.arbitrary N)
  have c := t.truth (all' 0 (all' 1 (arr (Fml.rel i 0 1).neg
      (arr (Fml.rel i 1 0).neg (.eq 0 1))))) (by simp [all',arr,Fml.Pure]) (by
    simp [real_all,Fml.Real,real_arr]; exact L.trichotomous) (fun _ => Classical.arbitrary N)
  simp [real_all,real_arr,Fml.Real] at a b c
  exact {irrefl := a,trans := b,trichotomous := c}

theorem Scene.original (m : Scene V H) (Q : Declared.Order) :
    Valid V (fun _ => True) (Original.wo Q) ↔ Claim H (edgeCode Q) := by
  letI : Nonempty U := ⟨H.omega⟩
  obtain ⟨_,g⟩ := Bare.named H
  letI : Nonempty (Num V) := g.frame.sorts.num
  have t := m.2.transfer (fun _ => False)
  rw [Bare.valid_wo H,Bare.Holds,Claim,restricted t,Descent.restrict_iff (Bare.Reglue.arithmetic H)]
  apply and_iff_right
  have l := linear t Q.full
  rw [Q.agreement t] at l
  have e := fun x y : {i // Descent.inside (Eliminate.relation H) Q.dom i} =>
    Declared.within (r:=Q.rel) x.property y.property
  exact { irrefl := fun x a => l.irrefl _ ((e x x).mpr a)
          trans := fun x y z a b => (e x z).mp (l.trans _ _ _ ((e x y).mpr a) ((e y z).mpr b))
          trichotomous := fun x y a b => Subtype.ext (l.trichotomous _ _ (mt (e x y).mp a) (mt (e y x).mp b)) }

theorem Universal.original (m : Universal H) (Q : Declared.Order) :
    Valid V (fun _ => True) (Original.wo Q) ↔ Q.otp < κ := by
  rw [m.1.original,m.read,edge_eq,ranked]

theorem proves (Q : Declared.Order) : Bare.proves truth Q ↔ Q.otp < κ := by
  rw [Bare.proof_iff truth_first]
  constructor
  · intro p
    obtain ⟨U,V,H,m⟩ := universal
    letI : Nonempty U := ⟨H.omega⟩
    exact (m.original Q).mp (p V ((true_model H).mpr m.faithful))
  intro l X _ W h
  obtain ⟨J,m⟩ := head h
  exact (m.1.original _).mpr (m.low (by rw [edge_eq,ranked]; exact l))

theorem spectrum : Bare.types truth = Bare.types Schema.KNamed := by
  ext x
  rw [show x ∈ Bare.types Schema.KNamed ↔ x < κ from by
    refine Iff.trans ?_ R5KFairOrdinary.source_iff
    exact exists_congr fun _ => and_congr ⟨source,fun t => t.1⟩ Iff.rfl]
  constructor
  · rintro ⟨Q,h,rfl⟩; exact (proves Q).mp h
  intro l
  obtain ⟨Q,_,rfl⟩ := R5KFairOrdinary.source_iff.mpr l
  exact ⟨Q,(proves Q).mpr l,rfl⟩

theorem same : Bare.pto truth = κ := congrArg sSup spectrum

end R5KUB
