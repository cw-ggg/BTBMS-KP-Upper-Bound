import R5KFairSelectCompact
import R5KFairRegular

/-! Recover an address before testing the source residual. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairSelect
open R5KFairEscape R5KFairSimultaneous R5KFairAudit R5KFairCompile R5KLogic R5KLowerGap
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic Function
open R5KLowerRestart.FairRun (X)
open R5KWorlds
open R5KLowerRestart.FairRun (graph)
open scoped Classical
open R5KFairAxioms
variable {α : Type} {a c : α} {Γ : List (N α)} {σ : α → Obj} {A : N Obj} {F : Set Formula} {B : Body} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {w u v : World} {i L q m n : ℕ} {f g : X → X} {d : Tree F false true [goal Q]}
  {T : Finset (Task F Q)}

structure Nonterminal (u : World) (A : N Obj) : Prop where
  good : A ≠ tr (seed (atom 0) (atom 1)) true Small.good.form
  test : ∀ x, Avail u x → A ≠ tr (Function.update (seed (atom 0) (atom 1)) 2 x) false Small.surjection.form

structure Raw (F : Set Formula) (L : ℕ) (u : World) (A : N Obj) (s : Site) (τ : ℕ → Obj) : Prop where
  mem : s.2 ∈ F
  base : Source.Base s.2
  cap : size s.2 ≤ L
  ready : Ready u τ
  eq : A = tr τ true s.2

theorem unpack (d : Tree F a c Γ) (guard : Nonterminal u A) (r : List Bool)
    (v : Visit B o ρ Q i L d σ w) (path : Walk B o ρ Q i L u A d σ w) :
    ∃ s ∈ sites d r, ∃ τ, Raw F L u A s τ ∧ History B o ρ Q i L u s τ d r σ w := by
  induction d generalizing w r with
  | ident | refl | subst => simp [Walk] at path
  | source p j b inst =>
    rw [Walk] at path
    obtain ⟨rfl,θ,rfl,rfl⟩ := path
    have a : Ready _ (σ ∘ θ) := fun k => v.1.ready (θ k)
    have sz : size p ≤ L := by
      have t := v.1.cap _ List.mem_cons_self
      unfold size
      rw [← N.depth_map θ,tr_map,Function.comp_id]
      exact t
    exact ⟨(r,p),by simp [sites],_,⟨j,b,sz,a,rfl⟩,
      by rw [History]; exact ⟨rfl,rfl,θ,rfl,rfl⟩⟩
  | good =>
    rw [Walk] at path
    exact (guard.good (by rw [path.2,v.1.small,v.1.large])).elim
  | test t =>
    rw [Walk] at path
    obtain ⟨rfl,h⟩ := path
    exact (guard.test _ (v.1.ready t) (by rw [h,v.1.small,v.1.large])).elim
  | weak _ _ ih =>
    rw [Walk] at path
    obtain ⟨s,j,τ,k,h⟩ := ih r path.1 path.2
    exact ⟨s,by rwa [sites],τ,k,by rw [History]; exact ⟨path.1,h⟩⟩
  | both _ _ ih jh | cut _ _ _ ih jh =>
    rw [Walk] at path
    obtain ⟨_,_,step,h|h⟩ := path
    · obtain ⟨s,j,τ,k,t⟩ := ih (false::r) h.1 h.2
      refine ⟨s,by rw [sites]; exact Finset.mem_union_left _ j,τ,k,?_⟩
      rw [History]; exact ⟨_,_,step,.inl ⟨h.1,t⟩⟩
    obtain ⟨s,j,τ,k,t⟩ := jh (true::r) h.1 h.2
    refine ⟨s,by rw [sites]; exact Finset.mem_union_right _ j,τ,k,?_⟩
    rw [History]; exact ⟨_,_,step,.inr ⟨h.1,t⟩⟩
  | left _ ih | right _ ih | ex _ _ ih =>
    rw [Walk] at path
    obtain ⟨_,_,step,h,t⟩ := path
    obtain ⟨s,j,τ,k,e⟩ := ih r h t
    refine ⟨s,by rwa [sites],τ,k,?_⟩
    rw [History]; exact ⟨_,_,step,h,e⟩
  | all _ ih =>
    rw [Walk] at path
    obtain ⟨_,_,_,step,a,h,t⟩ := path
    obtain ⟨s,j,τ,k,e⟩ := ih r h t
    refine ⟨s,by rwa [sites],τ,k,?_⟩
    rw [History]; exact ⟨_,_,_,step,a,h,e⟩
structure Actual (B : Body) (o : OrderD) (ρ : Valuation) (Q : Declared.Order)
    (d : Tree F false true [goal Q]) (i L : ℕ) (w : World) (s : Site) (τ : ℕ → Obj) : Prop where
  mem : s ∈ sites d []
  data : Raw F L w (tr τ true s.2) s τ
  obs : Observed B o ρ Q F i L w (tr τ true s.2)
  root : Visit B o ρ Q i L d initial w
  path : History B o ρ Q i L w s τ d [] initial w

theorem actual (r : LocalWalk B o ρ Q i L d initial w)
    (g : ∀ A, Observed B o ρ Q F i L w A → Nonterminal w A) :
    ∃ s τ, Actual B o ρ Q d i L w s τ := by
  obtain ⟨A,h,v,t⟩ := r
  obtain ⟨s,j,τ,a,p⟩ := unpack d (g A h) [] v t
  obtain rfl := a.eq
  exact ⟨_,_,j,a,h,v,p⟩

namespace Regular
open R5KFairRegular
open GapStudy.Separation OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA Val.Bounded

theorem actual_reg (r : Clash R5KFairRegular.B o ρ Q d i L w) (z : Core R5KFairRegular.B o ρ Q i L w)
    (pay : Pay w (bank L (L+1))) (cap : (goal Q).depth ≤ L) :
    ∃ s τ, Actual R5KFairRegular.B o ρ Q d i L w s τ := by
  apply actual
  · exact r.resolve_right (fun a => R5KFairRegular.root_closed z pay (by omega) (by omega) a.2)
  rintro A ⟨_,_,_,_,t⟩
  constructor
  · rintro rfl
    have h : N.Holds ambient (seed (atom 0) (atom 1)) (tr id true Small.good.form) := by
      simpa [tr_small_real Small.good.mat,Small.spec,seed] using good_ambient
    apply R5KFairRegular.family.exclude_all (o := o) (ρ := ρ) (L := L) (k := L+1)
      (R5KFairFamilies.seed_ready w) (some_name pay) h
    rwa [tr_map,comp_id]
  rintro x a rfl
  let τ := update (seed (atom 0) (atom 1)) 2 x
  have h : N.Holds ambient τ (tr id true (.neg Small.surjection.form)) := by
    rw [tr_small_real (.neg Small.surjection.mat)]
    simpa [Formula.Real,Small.spec,τ,seed] using test_ambient x
  apply R5KFairRegular.family.exclude_all (o := o) (ρ := ρ) (L := L) (k := L+1)
    (upd (R5KFairFamilies.seed_ready w) 2 a) (some_name pay) h
  rwa [tr_map,comp_id,R5KLogic.tr]

/-- A regular input has an ambient witness but no regular witness. -/
def Foreign (σ : ℕ → U) (p : Formula) := ∃ x : U, Mem V x (σ 2) ∧
  (∃ y : Obj, ¬Reg y ∧ EdgeCode.Sat ambient p (update (update (out σ) 0 x.val) 1 y)) ∧
  ∀ y : U, ¬Real (update (update σ 0 x) 1 y) p

theorem foreign {p : Formula} {σ : ℕ → U} (m : Matrix true p) (fr : ¬p.free false 3)
    (ok : Real σ (Schema.collect p)) (no : ¬R5KFairRegular.Actual σ (Schema.collect p)) :
    Foreign σ p := by
  rw [R5KFairRegular.Actual,Schema.collect_real m fr,Collected,Classical.not_imp] at no
  rw [Real,Schema.collect_real m fr,Collected] at ok
  have t (x y : U) := small_same m (update (update σ 0 x) 1 y)
  simp only [out,comp_update] at t
  have h : ¬∀ x : U, Mem V x (σ 2) → ∃ y, Real (update (update σ 0 x) 1 y) p := by
    intro haveAll
    obtain ⟨z,r⟩ := ok haveAll
    apply no.2
    refine ⟨z.val,fun a b => ?_⟩
    let x : U := ⟨a,b.1.inv b.2⟩
    obtain ⟨y,j,k⟩ := r x b.2
    exact ⟨y.val,⟨z.property,j⟩,(t x y).mpr k⟩
  push Not at h
  obtain ⟨x,a,b⟩ := h
  obtain ⟨y,c⟩ := no.1 x.val ⟨(σ 2).property,a⟩
  exact ⟨x,a,⟨y,fun r => b ⟨y,r⟩ ((t x ⟨y,r⟩).mp c),c⟩,b⟩

def Leak (p : Formula) (τ : ℕ → Obj) := ∃ j ∈ (R5KLogic.tr id true p).params, ¬Reg (τ j)

def Outcome (p : Formula) (τ : ℕ → Obj) := Leak p τ ∨
  ∃ (q : Formula) (σ : ℕ → U), p = Schema.collect q ∧ Matrix true q ∧ ¬q.free false 3 ∧
    (∀ j ∈ (R5KLogic.tr id true p).params, τ j = (σ j).val) ∧
    ((Gap σ q ∧ ∃ r, Escape σ q r) ∨ Foreign σ q)

theorem outcome {s : Site} {τ : ℕ → Obj} (a : R5KFairSelect.Actual R5KFairRegular.B o ρ Q d i L w s τ) :
    Outcome s.2 τ := by
  let A := R5KLogic.tr id true s.2
  have neg : ¬N.Holds ambient τ A := fun h =>
    R5KFairRegular.family.no_neg _ h a.data.ready a.obs.1.lose a.obs.2.1 a.data.cap
      (Nat.lt_succ_of_le a.data.cap) a.obs.2.2.2.1
  apply or_iff_not_imp_left.mpr
  intro h
  let σ := fun j => if r : Reg (τ j) then (⟨τ j,r⟩ : U) else small
  have eq (j) (t : j ∈ A.params) : τ j = (σ j).val := by
    have r : Reg (τ j) := Classical.byContradiction (fun u => h ⟨_,t,u⟩)
    simp only [σ,dif_pos r]
  have match' : Columns.Match R5KFairRegular.family A.params τ (out σ) :=
    ⟨fun j t _ => eq j t,fun i j k l => by rw [eq i j,eq k l]; rfl⟩
  have no : ¬R5KFairRegular.Actual σ s.2 := by
    have t := mt (Columns.transfer A match').mpr neg
    unfold A at t
    rw [tr_real (matrix a.data.base) _ _ (fun _ _ => False),comp_id] at t; exact t
  have claim {p : Formula} (b : Source.Base p) (n : ¬R5KFairRegular.Actual σ p) :
      ∃ q, p = Schema.collect q ∧ Matrix true q ∧ ¬q.free false 3 := by
    cases b with
    | ext => exact (n (Valid.ext.real σ).2.2).elim
    | pair => exact (n (Valid.pair.real σ).2.2).elim
    | union => exact (n (Valid.union.real σ).2.2).elim
    | separate m f => exact (n ((Valid.separate m f).real σ).2.2).elim
    | induction m f => exact (n ((Valid.induction m f).real σ).2.2).elim
    | collect m f => exact ⟨_,rfl,m,f⟩
  obtain ⟨q,e,m,f⟩ := claim a.data.base no
  refine ⟨q,σ,e,m,f,eq,?_⟩
  rw [e] at no
  by_cases good : Real σ (Schema.collect q)
  · exact .inr (foreign m f good no)
  have g := (gap_iff m f).mp good
  exact .inl ⟨g,g.escape⟩

end Regular
end R5KFairSelect
