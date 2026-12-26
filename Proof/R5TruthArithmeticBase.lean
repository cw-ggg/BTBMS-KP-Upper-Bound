import R5TruthArithmeticAtom
set_option autoImplicit false
namespace R5TruthArithmetic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth Formula
open R5AdmissibleModel R5AdmissibleSemantics R5UpperTruth OrdinalBridge
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} (A : R5UpperTruth.Frame L)

/-- 数与集合变量分用偶、奇槽。3 是数域，0 是 HC。 -/
abbrev num (i : ℕ) := 2*i+3+1
abbrev set (i : ℕ) := 2*i+4+1

def subset (i : ℕ) := Formula.all 2 (.imp (bel 2 (set i)) (bel 2 3))

noncomputable def body : Formula → Formula
  | .eq i j => .eq (num i) (num j)
  | .rel k i j => atom k (2*i+3) (2*j+3)
  | .mem i j => bel (num i) (set j)
  | .neg p => .neg (body p)
  | .and p q => .and (body p) (body q)
  | .ex i p => bounded (num i) 3 (body p)
  | .exSet i p => .ex (set i) (.and (subset i) (body p))

theorem subset_matrix (i) : Matrix false (subset i) :=
  Val.all_matrix _ (Val.imp_matrix (.mem _ _) (.mem _ _))

theorem body_matrix (p : Formula) : Matrix false (body p) := by
  induction p with
  | eq => exact .eq _ _
  | rel => exact atom_matrix _ _ _
  | mem => exact .mem _ _
  | neg _ ih => exact .neg ih
  | and _ _ ih jh => exact .both ih jh
  | ex _ _ ih => exact .bd _ _ (by unfold num; omega) ih
  | exSet _ _ ih => exact Val.ex_matrix _ (.both (subset_matrix _) ih)

def real (y : A.C) : N L → Prop := Reduct.read L.source y.val

theorem subset_real (i) (σ : ℕ → A.C) (w : σ 3=omegaC A) :
    EdgeCode.Sat (carrier A) (subset i) σ ↔ RealObj L.source (σ (set i)).val := by
  simp (disch:=first | decide | unfold set; omega) only [EdgeCode.Sat,subset,real_all,real_imp,
    Real,bel,update_of_ne,update_self,w]
  refine ⟨fun h x m => h ⟨x,A.trans _ (σ (set i)).property _ m⟩ m,fun h x => h x.val⟩

theorem reals (P : N L → Prop) : Reals L.source P ↔
    ∃y : A.C, RealObj L.source y.val ∧ real A y=P := by
  constructor
  · rintro ⟨x,m,rfl⟩
    exact ⟨⟨x,A.trans _ (A.inside A.B.D) _ ((A.shared _).mpr m)⟩,m,rfl⟩
  rintro ⟨y,m,rfl⟩
  exact ⟨_,m,rfl⟩

theorem body_real (p : Formula) (σ : ℕ → A.C) (ρ : ℕ → N L) (η : ℕ → N L → Prop)
    (w : σ 3=omegaC A) (z : σ 0=headC A)
    (h : ∀i, p.free false i → σ (num i)=numC A (ρ i))
    (u : ∀i, p.free true i → real A (σ (set i))=η i) :
    EdgeCode.Sat (carrier A) (body p) σ ↔ p.Real (test L) (Reals L.source) ρ η := by
  induction p generalizing σ ρ η with
  | eq i j =>
    change σ (num i)=σ (num j) ↔ ρ i=ρ j
    rw [h _ ⟨rfl,.inl rfl⟩,h _ ⟨rfl,.inr rfl⟩,numC_eq]
  | rel k i j =>
    exact atom_real A k (2*i+3) (2*j+3) _ _ z w
      (h _ ⟨rfl,.inl rfl⟩) (h _ ⟨rfl,.inr rfl⟩)
  | mem i j =>
    change Mem (carrier A) (σ (num i)) (σ (set j)) ↔ η j (ρ i)
    rw [h i rfl,← u j rfl]; rfl
  | neg p ih => exact not_congr (ih σ ρ η w z h u)
  | and p q ih jh =>
    exact and_congr
      (ih σ ρ η w z (fun i k => h i (.inl k)) (fun i k => u i (.inl k)))
      (jh σ ρ η w z (fun i k => h i (.inr k)) (fun i k => u i (.inr k)))
  | ex i p ih =>
    have ne : 3≠num i := by unfold num; omega
    have step (a) := ih (update σ (num i) (numC A a)) (update ρ i a) η
      (by rwa [update_of_ne ne]) (by rwa [update_of_ne (by unfold num; omega : 0≠num i)])
      (by
        intro j f
        by_cases e : j=i
        · subst j; simp
        rw [update_of_ne (by unfold num; omega : num j≠num i),update_of_ne e]
        exact h _ ⟨fun _ => e,f⟩)
      (by
        intro j f
        rw [update_of_ne (by unfold num set; omega : set j≠num i)]
        exact u _ ⟨by simp,f⟩)
    simp only [body,EdgeCode.Sat,bounded,Real,bel,update_self,update_of_ne ne,w]
    constructor
    · rintro ⟨x,m,s⟩
      obtain ⟨a,rfl⟩ := (numC_iff A _).mp m
      exact ⟨a,(step a).mp s⟩
    rintro ⟨a,s⟩
    exact ⟨_,(numC_iff A _).mpr ⟨a,rfl⟩,(step a).mpr s⟩
  | exSet i p ih =>
    have e (y) : update σ (set i) y 3=omegaC A := by
      rwa [update_of_ne (by unfold set; omega : 3≠set i)]
    have step (y) := ih (update σ (set i) y) ρ (update η i (real A y)) (e y)
      (by rwa [update_of_ne (by unfold set; omega : 0≠set i)])
      (by
        intro j f
        rw [update_of_ne (by unfold num set; omega : num j≠set i)]
        exact h _ ⟨by simp,f⟩)
      (by
        intro j f
        by_cases d : j=i
        · subst j; simp
        rw [update_of_ne (by unfold set; omega : set j≠set i),update_of_ne d]
        exact u _ ⟨fun _ => d,f⟩)
    have g (y) := subset_real A i _ (e y)
    simp only [update_self] at g
    constructor
    · rintro ⟨y,m,s⟩
      exact ⟨_,(reals A _).mpr ⟨_,(g y).mp m,rfl⟩,(step y).mp s⟩
    rintro ⟨P,m,s⟩
    obtain ⟨y,my,rfl⟩ := (reals A P).mp m
    exact ⟨y,(g y).mpr my,(step y).mpr s⟩

/-- n 是当前行的参数界，也可取整份（外部有限）证明的公共界。 -/
noncomputable def guard : ℕ → Formula
  | 0 => .eq 3 3
  | i+1 => .and (guard i) (.and (bel (num i) 3) (subset i))

def line (n : ℕ) (p : Formula) := Formula.imp names (.imp (guard n) (body p))

theorem guard_matrix (n) : Matrix false (guard n) := by
  induction n with
  | zero => exact .eq _ _
  | succ i ih => exact .both ih (.both (.mem _ _) (subset_matrix _))

theorem line_matrix (n p) : Matrix false (line n p) :=
  Val.imp_matrix names_matrix (Val.imp_matrix (guard_matrix _) (body_matrix _))

theorem guard_real (n) (σ : ℕ → A.C) (w : σ 3=omegaC A) :
    EdgeCode.Sat (carrier A) (guard n) σ ↔ ∀i<n,
      Mem (carrier A) (σ (num i)) (omegaC A) ∧ RealObj L.source (σ (set i)).val := by
  induction n with
  | zero => exact ⟨fun _ _ e => (Nat.not_lt_zero _ e).elim,fun _ => rfl⟩
  | succ i ih =>
    change EdgeCode.Sat _ (guard i) σ ∧ Mem (carrier A) (σ (num i)) (σ 3) ∧
      EdgeCode.Sat _ (subset i) σ ↔ _
    rw [ih,subset_real A i σ w,w]
    exact ⟨fun ⟨a,b⟩ j e => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ e)).elim (a j)
      (fun h => h.symm ▸ b),fun f => ⟨fun j e => f j (Nat.lt_succ_of_lt e),f i (Nat.lt_succ_self _)⟩⟩

theorem line_true {p : Formula} {n : ℕ} (l : p.bound ≤ n)
    (h : Valid (test L) (Reals L.source) p) (σ : ℕ → A.C) :
    EdgeCode.Sat (carrier A) (line n p) σ := by
  classical
  rw [EdgeCode.Sat,line,real_imp,real_imp,read_names]
  rintro ⟨w,z⟩ g
  have t := (guard_real A _ _ w).mp g
  let ρ (i : ℕ) := if e : i<n then ((numC_iff A _).mp (t i e).1).choose else (kit L).zero
  obtain ⟨P,m⟩ := (Bare.Reglue.arithmetic L.original).existsSet
  let η (i : ℕ) := if i<n then real A (σ (set i)) else P
  refine (body_real A p σ ρ η w z ?_ ?_).mpr (h ρ η ?_)
  · intro i f
    have e := lt_of_lt_of_le (Formula.free_lt f) l
    simp only [ρ,dif_pos e]
    exact ((numC_iff A _).mp (t i e).1).choose_spec.symm
  · intro i f
    simp only [η,if_pos (lt_of_lt_of_le (Formula.free_lt f) l)]
  intro i
  by_cases e : i<n
  · simp only [η,if_pos e]
    exact ⟨_,(t i e).2,rfl⟩
  simpa only [η,if_neg e] using m

theorem base_true {p : Formula} {n : ℕ} (l : p.bound ≤ n) (h : Base paBase p) (σ : ℕ → A.C) :
    EdgeCode.Sat (carrier A) (line n p) σ :=
  line_true A l ((Bare.Reglue.arithmetic L.original).base p h) σ
end
end R5TruthArithmetic
