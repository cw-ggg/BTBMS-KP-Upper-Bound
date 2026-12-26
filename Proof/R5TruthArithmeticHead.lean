import R5UpperKBTruth

/-! 在外层传递载体中用纯隶属式指定原数域和原程序的量词域。 -/
set_option autoImplicit false
namespace R5TruthArithmetic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth Formula
open R5AdmissibleModel R5AdmissibleSemantics R5UpperTruth OrdinalBridge
noncomputable section
variable {U X : Type} {V : Relation U} {T : Relation X}

/-- 只核验域内的有界单射条件。 -/
def counts : Formula :=
  .and (.all 7 (.imp (bel 7 5) (bounded 8 3 (Graph.entry 6 7 8))))
    (.and (.all 7 (.imp (bel 7 5) (.all 8 (.imp (bel 8 3) (.all 9 (.imp (bel 9 3)
      (.imp (Graph.entry 6 7 8) (.imp (Graph.entry 6 7 9) (.eq 8 9)))))))))
    (.all 7 (.imp (bel 7 3) (.all 8 (.imp (bel 8 5) (.all 9 (.imp (bel 9 5)
      (.imp (Graph.entry 6 8 7) (.imp (Graph.entry 6 9 7) (.eq 8 9))))))))))

def small (V : Relation U) (w x : U) := ∃t g, Head.Trans V t ∧ Mem V x t ∧
  GapStudy.Separation.Fits V t w g

def names : Formula := .and Schema.natural (.all 4 (iffF (bel 4 0)
  (.ex 5 (.ex 6 (.and (Index.transitive 5) (.and (bel 4 5) counts))))))

theorem counts_real {σ : ℕ → U} {D : (U → Prop) → Prop} {η : ℕ → U → Prop} :
    counts.Real V D σ η ↔ GapStudy.Separation.Fits V (σ 5) (σ 3) (σ 6) := by
  simp (disch:=decide) only [counts,GapStudy.Separation.Fits,Real,real_all,real_imp,bounded,
    Graph.entry_real,bel,Mem,update_self,update_of_ne]

theorem names_real {σ : ℕ → U} {D : (U → Prop) → Prop} {η : ℕ → U → Prop} :
    names.Real V D σ η ↔ Head.Omega V (σ 3) ∧ ∀x, Mem V x (σ 0) ↔ small V (σ 3) x := by
  simp (disch:=decide) only [names,small,Real,real_all,Schema.natural_real,real_iffF,
    Index.transitive_real,counts_real,bel,Mem,update_self,update_of_ne]

theorem names_matrix : Matrix false names := by
  unfold names counts Schema.natural Index.transitive bounded
  repeat' first
    | apply Val.iff_matrix | apply Parse.inductive_matrix | apply Val.all_matrix
    | apply Val.imp_matrix | apply Pure.entry_matrix | apply Val.ex_matrix | apply Matrix.eq
    | apply Matrix.mem | apply Matrix.both

theorem push (B : Passage V T) {w x : U} (p : small V w x) : small T (B.e w) (B.e x) := by
  obtain ⟨t,g,tr,h,a,b,c⟩ := p
  refine ⟨_,B.e g,(B.transitive t).mp tr,(B.mem _ _).mp h,?_,?_,?_⟩
  · intro y m
    obtain ⟨u,rfl⟩ := B.down _ _ m
    obtain ⟨i,k,e⟩ := a u ((B.mem _ _).mpr m)
    exact ⟨_,(B.mem _ _).mp k,(B.entry _ _ _).mp e⟩
  · intro y m i l j r s q
    obtain ⟨u,rfl⟩ := B.down _ _ m
    obtain ⟨i,rfl⟩ := B.down _ _ l
    obtain ⟨j,rfl⟩ := B.down _ _ r
    exact congrArg B.e (b u ((B.mem _ _).mpr m) i ((B.mem _ _).mpr l) j ((B.mem _ _).mpr r)
      ((B.entry _ _ _).mpr s) ((B.entry _ _ _).mpr q))
  intro i m y l z r s q
  obtain ⟨i,rfl⟩ := B.down _ _ m
  obtain ⟨u,rfl⟩ := B.down _ _ l
  obtain ⟨v,rfl⟩ := B.down _ _ r
  exact congrArg B.e (c i ((B.mem _ _).mpr m) u ((B.mem _ _).mpr l) v ((B.mem _ _).mpr r)
    ((B.entry _ _ _).mpr s) ((B.entry _ _ _).mpr q))

theorem omega_down {w a : U} (o : Head.Omega V w) (tr : Head.Trans V a) (m : Mem V w a) :
    Head.Omega (inner V a) ⟨w,m⟩ :=
  ⟨(Inside.inductive_iff tr _).mpr o.1,fun y h z => o.2 y.val ((Inside.inductive_iff tr _).mp h) z.val⟩

variable [Nonempty U] {L : Layer V} (A : R5UpperTruth.Frame L)
abbrev carrier := inner (inL V) A.c
abbrev omegaC : A.C := ⟨_,A.inside L.numObj⟩
abbrev headC : A.C := ⟨_,A.inside A.Z⟩
abbrev emb (x : L.M) : A.C := ⟨x.val,A.inside x⟩

theorem omega_eq (w : A.C) : Head.Omega (carrier A) w ↔ w=omegaC A := by
  have o := omega_down L.H.same_numbers A.trans (A.inside L.numObj)
  constructor
  · intro h
    apply Subtype.ext
    apply L.H.innerCore.ext
    exact fun x => ⟨fun m => h.2 _ o.1 ⟨x,A.trans _ w.property _ m⟩ m,
      fun m => o.2 w h.1 ⟨x,A.trans _ (omegaC A).property _ m⟩ m⟩
  rintro rfl
  exact o

theorem head_iff (x : A.C) : Mem (carrier A) x (headC A) ↔ small (carrier A) (omegaC A) x := by
  letI : Nonempty L.M := ⟨L.numObj⟩
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  constructor
  · intro m
    let y : L.M := ⟨x.val,L.trans _ A.Z.property _ m⟩
    have o := omega_down L.H.same_numbers L.trans L.numObj.property
    obtain ⟨t,g,r,k,i⟩ := L.model.level_hered o L.same_first (RealLayer.named_level A.marked)
      (show Mem (inner (inL V) L.c) y A.Z from m)
    let B : Passage (inner (inL V) L.c) (carrier A) := {
      e := ⟨emb A,fun _ _ e => Subtype.ext (congrArg (fun z : A.C => z.val) e)⟩
      mem := fun _ _ => Iff.rfl
      down := fun u z h => ⟨⟨z.val,L.trans _ u.property _ h⟩,rfl⟩
      finite := fun u => ((L.H.innerCore.passage L.trans L.numObj.property).finite u).trans
        (A.passage.finite (emb A u)).symm }
    exact push B (w:=L.numObj) (x:=y) ⟨t,g,r,k,i.fits⟩
  intro h
  obtain ⟨t,g,r,k,i⟩ := push A.passage h
  obtain ⟨f,q⟩ := i.clean L.H.class_kp
  change Mem (inL V) x.val A.Z.val
  rw [A.hc]
  exact (L.inner_view _).mpr ⟨t,f,r,k,q⟩

theorem read_names {σ : ℕ → A.C} {D : (A.C → Prop) → Prop} {η : ℕ → A.C → Prop} :
    names.Real (carrier A) D σ η ↔ σ 3=omegaC A ∧ σ 0=headC A := by
  rw [names_real,omega_eq]
  refine and_congr_right fun e => ?_
  rw [e]
  constructor
  · intro h
    apply Subtype.ext
    apply L.H.innerCore.ext
    intro x
    exact ⟨fun m => (head_iff A ⟨x,A.trans _ (σ 0).property _ m⟩).mpr ((h _).mp m),
      fun m => (h ⟨x,A.trans _ (headC A).property _ m⟩).mpr ((head_iff A _).mp m)⟩
  intro h
  rw [h]
  exact head_iff A
end
end R5TruthArithmetic
