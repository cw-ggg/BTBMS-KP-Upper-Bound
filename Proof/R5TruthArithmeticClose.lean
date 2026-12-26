import R5TruthArithmeticBase
set_option autoImplicit false
namespace R5TruthArithmetic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth Formula
open R5AdmissibleModel R5AdmissibleSemantics R5UpperTruth OrdinalBridge
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} (A : R5UpperTruth.Frame L)

/-- 只按实际出现的名称添加量词，大程序号和大标签不造成空槽枚举。 -/
noncomputable def params : Formula → List ℕ
  | .eq i j | .rel _ i j | .mem i j => [i,j]
  | .neg p | .ex _ p | .exSet _ p => params p
  | .and p q => params p ++ params q

theorem covers {p : Formula} {s : Bool} {i : ℕ} (h : p.free s i) : i ∈ params p := by
  induction p with
  | eq | rel => simpa [params] using h.2
  | mem => cases s <;> simp_all [params,Formula.free]
  | neg _ ih => exact ih h
  | and _ _ ih jh => exact List.mem_append.mpr (h.imp ih jh)
  | ex _ _ ih | exSet _ _ ih => exact ih h.2

noncomputable def close : List ℕ → Formula → Formula
  | [], q => q
  | i::l, q => Val.Bounded.every (num i) 3 (.all (set i) (.imp (subset i) (close l q)))

def sealedLine (p : Formula) : Formula :=
  .ex 3 (.ex 0 (.and names (close (params p) (body p))))

theorem close_matrix (l : List ℕ) {q : Formula} (h : Matrix false q) : Matrix false (close l q) := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    exact every_matrix (by unfold num; omega)
      (Val.all_matrix _ (Val.imp_matrix (subset_matrix _) ih))

theorem sealed_matrix (p) : Matrix false (sealedLine p) :=
  Val.ex_matrix _ (Val.ex_matrix _ (.both names_matrix (close_matrix _ (body_matrix p))))

def Typed (σ : ℕ → A.C) (i : ℕ) :=
  Mem (carrier A) (σ (num i)) (omegaC A) ∧ RealObj L.source (σ (set i)).val

theorem close_true (p : Formula) (h : Valid (test L) (Reals L.source) p) (l : List ℕ)
    (σ : ℕ → A.C) (w : σ 3=omegaC A) (z : σ 0=headC A)
    (t : ∀i ∈ params p, i ∉ l → Typed A σ i) :
    EdgeCode.Sat (carrier A) (close l (body p)) σ := by
  classical
  induction l generalizing σ with
  | nil =>
    have u (i) (e : i ∈ params p) := t i e (by simp)
    let ρ (i : ℕ) := if e : i ∈ params p then ((numC_iff A _).mp (u i e).1).choose else (kit L).zero
    obtain ⟨P,m⟩ := (Bare.Reglue.arithmetic L.original).existsSet
    let η (i : ℕ) := if i ∈ params p then real A (σ (set i)) else P
    refine (body_real A p σ ρ η w z ?_ ?_).mpr (h ρ η ?_)
    · intro i f
      simp only [ρ,dif_pos (covers f)]
      exact ((numC_iff A _).mp (u i (covers f)).1).choose_spec.symm
    · intro i f
      simp only [η,if_pos (covers f)]
    intro i
    by_cases e : i ∈ params p
    · simp only [η,if_pos e]
      exact ⟨_,(u i e).2,rfl⟩
    simpa only [η,if_neg e] using m
  | cons i l ih =>
    have ne : num i≠3 := by unfold num; omega
    rw [EdgeCode.Sat,close,Val.Bounded.every_real ne,w]
    intro x m
    rw [real_all]
    intro y
    rw [real_imp]
    let τ := update (update σ (num i) x) (set i) y
    have w' : τ 3=omegaC A := by
      simp (disch:=omega) only [τ,set,num,update_of_ne,w]
    have z' : τ 0=headC A := by
      simp (disch:=omega) only [τ,set,num,update_of_ne,z]
    intro s
    have r := (subset_real A i τ w').mp s
    apply ih τ w' z'
    intro j e n
    by_cases a : j=i
    · subst j
      refine ⟨?_,r⟩
      simpa (disch:=omega) only [τ,num,set,update_of_ne,update_self] using m
    have d := t j e (by simp [a,n])
    simpa (disch:=omega) only [Typed,τ,num,set,update_of_ne] using d

theorem unclose (p : Formula) (ρ : ℕ → N L) (κ : ℕ → A.C)
    (r : ∀i, RealObj L.source (κ i).val) (l : List ℕ) (σ : ℕ → A.C)
    (w : σ 3=omegaC A) (z : σ 0=headC A)
    (t : ∀i ∈ params p, i ∉ l → σ (num i)=numC A (ρ i) ∧ σ (set i)=κ i)
    (u : EdgeCode.Sat (carrier A) (close l (body p)) σ) :
    p.Real (test L) (Reals L.source) ρ (real A ∘ κ) := by
  induction l generalizing σ with
  | nil =>
    exact (body_real A p σ ρ _ w z (fun i f => (t i (covers f) (by simp)).1)
      (fun i f => congrArg (real A) (t i (covers f) (by simp)).2)).mp u
  | cons i l ih =>
    have ne : num i≠3 := by unfold num; omega
    rw [EdgeCode.Sat,close,Val.Bounded.every_real ne,w] at u
    let τ := update (update σ (num i) (numC A (ρ i))) (set i) (κ i)
    have w' : τ 3=omegaC A := by
      simp (disch:=omega) only [τ,set,num,update_of_ne,w]
    have z' : τ 0=headC A := by
      simp (disch:=omega) only [τ,set,num,update_of_ne,z]
    have sub := (subset_real A i τ w').mpr (by simpa only [τ,update_self] using r i)
    have g := u _ ((numC_iff A _).mpr ⟨ρ i,rfl⟩)
    refine ih τ w' z' ?_ ((real_imp _ _).mp ((real_all _ _).mp g (κ i)) sub)
    intro j e n
    by_cases a : j=i
    · subst j
      simp (disch:=omega) only [τ,num,set,update_of_ne,update_self,and_self]
    have d := t j e (by simp [a,n])
    simpa (disch:=omega) only [τ,num,set,update_of_ne] using d

theorem sealed_iff (p : Formula) (σ : ℕ → A.C) :
    EdgeCode.Sat (carrier A) (sealedLine p) σ ↔ Valid (test L) (Reals L.source) p := by
  constructor
  · rintro ⟨w,z,g,u⟩ ρ η t
    obtain ⟨m,k⟩ := (read_names A).mp g
    choose κ r e using fun i => (reals A _).mp (t i)
    rw [← show real A ∘ κ=η from funext e]
    exact unclose A p ρ κ r _ _ m k (fun _ b l => (l b).elim) u
  intro h
  let τ := update (update σ 3 (omegaC A)) 0 (headC A)
  have w : τ 3=omegaC A := by simp [τ]
  have z : τ 0=headC A := by simp [τ]
  exact ⟨omegaC A,headC A,(read_names A (σ:=τ)).mpr ⟨w,z⟩,
    close_true A p h _ τ w z (fun _ e u => (u e).elim)⟩

end
end R5TruthArithmetic
