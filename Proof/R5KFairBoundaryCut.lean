import R5KFairCheckpoint

/-! Restrict a K proof on a possibly proper recursive domain. Only the
inclusion of domains has to hold inside arbitrary marked models. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairBoundary
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OmegaY.PTO.Gap
open Thin Reduct GapStudy.Separation Ordinal
open R5KFairLevels (O)
open R5KFairCheckpoint (target)
open Nat.Partrec (Code)
open scoped Classical
variable {P Q : Declared.Order} {α : O} {N : Type} {W : ℕ → N → N → Prop}

/-- Compare the two results with the pair (1,1). -/
def meetCode (a b : ℕ) : ℕ :=
  let one : Code := .comp .succ .zero
  let c : Code := .pair (Denumerable.ofNat Code a) (Denumerable.ofNat Code b)
  indexOf (.comp (Raw.runCode c) (.pair (.pair .left .right) (.pair one one)))

theorem meet_real (R : Raw W) (a b : ℕ) (x y : N) :
    W (meetCode a b) x y ↔ W a x y ∧ W b x y := by
  let A := Denumerable.ofNat Code a
  let B := Denumerable.ofNat Code b
  let z := R.S R.zero
  let t := R.pair x y
  let one : Code := .comp .succ .zero
  have u : R.run one t z := (R.comp_eq ..).mpr ⟨_,(R.zero_eq ..).mpr rfl,(R.succ_eq ..).mpr rfl⟩
  have v : R.run (.pair (.pair .left .right) (.pair one one)) t (R.pair t (R.pair z z)) :=
    (R.pair_eq ..).mpr ⟨_,_,(R.pair_eq ..).mpr ⟨_,_,(R.left_eq ..).mpr rfl,
      (R.right_eq ..).mpr rfl,(R.pair_unpair _).symm⟩,(R.pair_eq ..).mpr ⟨_,_,u,u,rfl⟩,rfl⟩
  have e : W (meetCode a b) x y ↔ R.run (.pair A B) t (R.pair z z) := by
    rw [meetCode,R.test,R.comp_eq,← R.graph,Raw.runIndex,R.test]
    exact ⟨fun ⟨_,h,k⟩ => R.functional _ _ _ _ h v ▸ k,fun h => ⟨_,v,h⟩⟩
  have aa : indexOf A = a := Denumerable.encode_ofNat _
  have bb : indexOf B = b := Denumerable.encode_ofNat _
  rw [e,R.pair_eq,← aa,← bb,R.test,R.test]
  constructor
  · rintro ⟨i,j,l,r,h⟩
    have p : z = i := by simpa only [R.left_pair] using congrArg R.left h
    have q : z = j := by simpa only [R.right_pair] using congrArg R.right h
    subst i j; exact ⟨l,r⟩
  exact fun ⟨l,r⟩ => ⟨_,_,l,r,rfl⟩

def narrow (d : Option ℕ) (b : ℕ) : Option ℕ :=
  some (match d with | none => b | some a => meetCode a b)

theorem inside (R : Raw W) (d : Option ℕ) (b : ℕ) (x : N) :
    Descent.inside W (narrow d b) x ↔ Descent.inside W d x ∧ W b x x := by
  cases d <;> simp [Descent.inside,narrow,meet_real R]

theorem restrictK (pr : Bare.proves Schema.KNamed P) (same : Q.rel = P.rel)
    {b : ℕ} (dom : Q.dom = narrow P.dom b) : Bare.proves Schema.KNamed Q := by
  rw [Schema.same_wo,Bare.proof_iff (fun _ h => Schema.marked_first h)] at pr ⊢
  intro U _ V hyp
  obtain ⟨M,_⟩ := (Bare.plus_models 1).mp (Schema.blocks hyp 0)
  let H := M.toHeadData
  let W := Eliminate.relation H
  obtain ⟨_,g⟩ := Bare.named H
  letI : Nonempty (Num V) := g.frame.sorts.num
  have m : ModelOf paBase W (Reals V) := by
    unfold W; rw [← Eliminate.tests_eq]; exact g.frame.aca
  have sub {x} (h : Descent.inside W Q.dom x) : Descent.inside W P.dom x := by
    rw [dom] at h
    exact ((inside m.pa.choose _ _ _).mp h).1
  obtain ⟨lin,ind⟩ := (Bare.valid_wo H _).mp (pr V hyp)
  apply (Bare.valid_wo H _).mpr
  unfold Bare.Holds
  rw [same]
  refine ⟨{ irrefl := fun x => lin.irrefl ⟨x.val,sub x.property⟩
            trans := fun x y z => lin.trans ⟨x.val,sub x.property⟩ ⟨y.val,sub y.property⟩ ⟨z.val,sub z.property⟩
            trichotomous := fun x y a b => Subtype.ext (congrArg (fun v => v.val)
              (lin.trichotomous ⟨x.val,sub x.property⟩ ⟨y.val,sub y.property⟩ a b)) },?_⟩
  apply (Descent.restrict_iff m _ _).mp
  intro Y hY prog x
  by_cases hx : Descent.inside W P.dom x
  · exact ind Y hY (fun i _ ih => prog i fun j l => ih j (sub l.1) l.2.2) x hx
  exact prog x fun _ l => (hx (sub l.2.1)).elim

abbrev Dom (Q : Declared.Order) := {x // Descent.inside standard Q.dom x}
abbrev rel (Q : Declared.Order) (x y : Dom Q) := standard Q.rel x.val y.val

theorem cut (pr : Bare.proves Schema.KNamed P) (i : Dom P) :
    ∃ Q : Declared.Order, Q.rel = P.rel ∧ Bare.proves Schema.KNamed Q ∧
      Q.otp = @typein _ (rel P) P.wo i ∧
      ∀ x, Descent.inside standard Q.dom x ↔ Descent.inside standard P.dom x ∧ standard P.rel x i.val := by
  letI := P.wo
  let A := fun x => Descent.restrict standard P.dom P.rel x i.val
  have a : ComputablePred A := Computable.computablePred
    (P.edge_dec.decide.comp (Computable.id.pair (Computable.const i.val)))
  obtain ⟨b,e⟩ := standard_names (fun x _ => A x)
    (show ComputablePred (fun z : ℕ × ℕ => A z.1) from
      Computable.computablePred (a.decide.comp Computable.fst)).to_re
  let d := narrow P.dom b
  have eq (x : ℕ) : Descent.inside standard d x ↔ A x := by
    rw [inside Raw.standardModel,e]; exact ⟨And.right,fun h => ⟨h.1,h⟩⟩
  have dom (x : ℕ) : Descent.inside standard d x ↔ Descent.inside standard P.dom x ∧ standard P.rel x i.val := by
    rw [eq]; exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,i.property,h.2⟩⟩
  have edge : ComputablePred (fun z : ℕ × ℕ => Descent.restrict standard d P.rel z.1 z.2) := by
    apply Computable.computablePred
    apply ((a.decide.comp Computable.fst).cond ((a.decide.comp Computable.snd).cond P.edge_dec.decide
      (Computable.const false)) (Computable.const false)).of_eq
    intro z
    by_cases x : A z.1 <;> by_cases y : A z.2 <;>
      simp [Descent.restrict,eq,x,y]
    simp [x.1,y.1]
  let f : {x // Descent.inside standard d x} ≃ {x : Dom P // rel P x i} := {
    toFun x := ⟨⟨x.val,((dom _).mp x.property).1⟩,((dom _).mp x.property).2⟩
    invFun x := ⟨x.val.val,(dom _).mpr ⟨x.val.property,x.property⟩⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  let r := Subrel (rel P) (fun x => rel P x i)
  let E : (fun x y : {x // Descent.inside standard d x} => standard P.rel x.val y.val) ≃r r :=
    ⟨f,Iff.rfl⟩
  let Q : Declared.Order := ⟨d,P.rel,a.of_eq (fun x => (eq x).symm),edge,E.toRelEmbedding.isWellOrder⟩
  letI := Q.wo
  exact ⟨Q,rfl,restrictK pr rfl (b:=b) rfl,(type_eq.mpr ⟨E⟩).trans (type_subrel (rel P) i),dom⟩

theorem spectrum (h : α < target) : α ∈ Bare.types Schema.KNamed := by
  obtain ⟨P,p,k⟩ : ∃ P, Bare.proves Schema.KNamed P ∧ α < P.otp := by
    by_contra! no; exact h.not_ge (Bare.pto_le no)
  letI := P.wo
  obtain ⟨i,r⟩ := typein_surj (rel P) k
  obtain ⟨Q,_,pr,t,_⟩ := cut p i
  exact ⟨Q,pr,t.trans r⟩

#print axioms spectrum
end R5KFairBoundary
