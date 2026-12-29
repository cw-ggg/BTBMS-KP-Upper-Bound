import R5KFairSelectCoherent
import R5KFairParameters

/-! A concrete menu of four interpretations on each original tree. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairSelect
open R5KFairEscape R5KFairSimultaneous R5KFairAudit R5KFairCompile R5KLogic R5KLowerGap
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic Function
open R5KLowerRestart.FairRun (X)
open R5KWorlds
open R5KLowerRestart.FairRun (graph)
open scoped Classical
variable {F : Set Formula} {B : Body} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {w u v : World} {i L q m n : ℕ} {f g : X → X} {d : Tree F false true [goal Q]}
  {T : Finset (Task F Q)}

open R5KFairAxioms
open GapStudy.Separation OmegaY.PTO.Gap.Thin OneY.PairPTO OneY.PairPTO.ACA
abbrev param := R5KFairParameters.body
abbrev reg := R5KFairRegular.B
variable {p : Formula} {s : Site} {τ : ℕ → Obj}

open R5KFairParameters in
theorem paramSafe (a : Supported p) : Safe p := by
  cases a with
  | ext => exact safe_ext
  | pair => exact safe_pair
  | union => exact safe_union
  | separate m f => exact safe_sep m f
  | @constant i l r j => exact safe_collect (.eq 1 i) (by simp [Formula.free,Ne.symm j]) (.inr (R5KFairParameters.cap_eq l r))
  | gather => exact safe_collect (.mem _ _) (by simp [Formula.free,bel]) (.inr R5KFairParameters.cap_member)
  | copy =>
    apply safe_collect (.eq _ _) (by simp [Formula.free])
    right
    intro w σ a
    exact ⟨_,a 2,fun x h => ⟨_,h,by simp [R5KFairParameters.Holds,R5KFairParameters.Sat,Formula.Real]⟩⟩

theorem paramClean (d : Tree F false true [goal Q]) : Clean param o ρ Q d i L m w := by
  rintro u A ⟨_,_,_,_,t⟩ _
  constructor
  · rintro rfl; exact R5KFairParameters.trace_good t
  · rintro y a rfl; exact R5KFairParameters.trace_test a t
  · rintro P y e l a rfl; exact R5KFairParameters.trace_root e l a t
  rintro p _ b τ a rfl
  have ng : ¬Supported p := fun h => (paramSafe h).2 a t
  cases R5KFairParameters.classify b a t with
  | collect g j _ _ => exact .collect g j ng
  | induction g j => exact .induction g j ng

theorem distinct (o : OrderD) : body ≠ family ∧ body ≠ param ∧ family ≠ param ∧
    reg ≠ body ∧ reg ≠ family ∧ reg ≠ param := by
  obtain ⟨_,u,a,b,c⟩ := R5KFairAxioms.concrete o 9 le_rfl
  have x : Trace body o _ 9 10 u (tr allZero true oneReq) := trackTr a b gap_size.le (zero_ready u) c
  obtain ⟨_,v,_,_,_,_,y⟩ := R5KFairFamilies.contrast o 10 le_rfl
  let n := size Small.extension.form
  obtain ⟨_,_,_,_,_,r,_,t,_⟩ := R5KFairRegular.concrete o n (n+1) le_rfl (Nat.lt_succ_self _)
  refine ⟨fun e => R5KFairFamilies.trace_single (zero_ready u) (e ▸ x),
    fun e => R5KFairParameters.safe_single.2 (zero_ready u) (e ▸ x),?_,?_,?_,?_⟩
  · intro e; change Trace family _ _ _ _ _ _ at y; rw [e] at y
    exact R5KFairParameters.safe_omega.2 (zero_ready v) y
  · intro e; change Trace reg _ _ _ _ _ _ at t; rw [e] at t; exact trace_ext r t
  · intro e; change Trace reg _ _ _ _ _ _ at t; rw [e] at t; exact R5KFairFamilies.trace_ext r t
  intro e; change Trace reg _ _ _ _ _ _ at t; rw [e] at t; exact R5KFairParameters.trace_ext r t

theorem paramMiss (a : OnSite param o ρ Q d i L w s τ) : R5KFairParameters.Residual s.2 ∧
    ¬R5KFairParameters.Safe s.2 ∧ s.2 ≠ oneReq ∧ s.2 ≠ twoReq ∧
    ∀ l, s.2 ≠ Schema.collect (R5KFairParameters.nested l 1 5) := by
  have t := a.obs.2.2.2.2
  have no : ¬R5KFairParameters.Safe s.2 := fun j => j.2 a.data.ready t
  exact ⟨R5KFairParameters.classify a.data.base a.data.ready t,no,
    fun e => no (e.symm ▸ R5KFairParameters.safe_single),fun e => no (e.symm ▸ R5KFairParameters.safe_omega),
    fun l e => no (e.symm ▸ R5KFairParameters.safe_word l)⟩

variable {addr : Task F Q → Site}

def four (d : Tree F false true [goal Q]) : Finset (Task F Q) :=
  {(d,body),(d,family),(d,param),(d,reg)}

structure Four (d : Tree F false true [goal Q]) (o : OrderD) (i L : ℕ) (w : World)
    (addr : Task F Q → Site) : Prop where
  old : ∃ τ, OnSite body o (rank Q) Q d i L w (addr (d,body)) τ
  tower : ∃ τ, OnSite family o (rank Q) Q d i L w (addr (d,family)) τ
  parameters : ∃ τ, OnSite param o (rank Q) Q d i L w (addr (d,param)) τ
  regular : ∃ τ, Actual reg o (rank Q) Q d i L w (addr (d,reg)) τ ∧
    Regular.Outcome (addr (d,reg)).2 τ

theorem of_marked (b : ∀ t ∈ four d, marked t o (rank Q) i L m w (addr t)) : Four d o i L w addr := by
  obtain ⟨τ,k⟩ := (b (d,reg) (by simp [four])).2.2 rfl
  exact ⟨(b (d,body) (by simp [four])).2.1 (clean d w),
    (b (d,family) (by simp [four])).2.1 (familyClean d w),
    (b (d,param) (by simp [four])).2.1 (paramClean d w),τ,k,Regular.outcome k⟩

theorem Coherent.four (a : Coherent o Q i addr) (d : Tree F false true [goal Q])
    (M : ℕ) (T : Finset (Task F Q)) : ∃ x, Trial o Q i M x ∧ Four d o i x.1 x.2.2 addr ∧
      ∀ t ∈ T, Fits x.2.1 t ∧ marked t o (rank Q) i x.1 x.2.1 x.2.2 (addr t) := by
  obtain ⟨x,t,h⟩ := a.play M (R5KFairSelect.four d ∪ T)
  exact ⟨x,t,of_marked (m := x.2.1) (fun j k => (h j (Finset.mem_union_left _ k)).2),
    fun j k => h j (Finset.mem_union_right _ k)⟩

theorem needed (e : Essential Q F) (a : OnSite B o ρ Q d i L w s τ) : Indispensable Q F s.2 :=
  ⟨a.data.mem,a.data.base,a.data.residual,e.indispensable a.data.mem,fun d => e.occurs d a.data.mem⟩

structure Laws (Q : Declared.Order) (o : OrderD) (d : Tree F false true [goal Q])
    (addr : Task F Q → Site) : Prop where
  old : Indispensable Q F (addr (d,body)).2 ∧ R5KFairInduction.Remaining o Q (addr (d,body)).2
  tower : Indispensable Q F (addr (d,family)).2 ∧ ¬R5KFairFamilies.Supported (addr (d,family)).2
  parameters : Indispensable Q F (addr (d,param)).2 ∧ R5KFairParameters.Residual (addr (d,param)).2 ∧
    ¬R5KFairParameters.Safe (addr (d,param)).2
  regular : (addr (d,reg)).2 ∈ F ∧ ¬Prov (F \ {(addr (d,reg)).2}) false true [goal Q] ∧
    ∀ q, Matrix false q → ¬q.free false 1 → (addr (d,reg)).2 ≠ Schema.foundation q
  split : (addr (d,body)).2 = oneReq → (addr (d,family)).2 = twoReq →
    3 ≤ (four d |>.image (fun t => (addr t).2)).card

theorem Coherent.laws (a : Coherent o Q i addr) (e : Essential Q F)
    (d : Tree F false true [goal Q]) : Laws Q o d addr := by
  obtain ⟨_,_,x,_⟩ := a.four d 0 ∅
  obtain ⟨_,j⟩ := x.old
  obtain ⟨_,b⟩ := x.tower
  obtain ⟨_,p⟩ := x.parameters
  obtain ⟨τ,r,_⟩ := x.regular
  obtain ⟨c,n,u,v,_⟩ := paramMiss p
  have pers : R5KFairInduction.Persistent o Q (addr (d,body)).2 := by
    intro L len _ k
    obtain ⟨_,⟨big,_⟩,x,_⟩ := a.four d (max L k) ∅
    obtain ⟨_,w⟩ := x.old
    obtain ⟨z,pay,_,neg,_⟩ := w.obs
    exact ⟨rank Q,i,_,_,⟨z.lose,len,z.num,z.bad⟩,pay.lower (by unfold bank; omega),w.data.ready,neg⟩
  refine ⟨⟨needed e j,R5KFairInduction.sharpen j.data.residual pers⟩,
    ⟨needed e b,b.familyResidual.2.1⟩,⟨needed e p,c,n⟩,
    ⟨r.data.mem,e.indispensable r.data.mem,?_⟩,?_⟩
  · intro q mat f h
    have neg := r.obs.2.2.2.1
    have cap := r.data.cap
    rw [h] at neg cap
    exact R5KFairRegular.family.induction_closed τ mat f r.data.ready r.obs.1.lose r.obs.2.1 cap
      (Nat.lt_succ_of_le cap) neg
  intro h k
  let V : Finset Formula := {oneReq,twoReq,(addr (d,param)).2}
  have size : V.card = 3 := by
    have l : oneReq ≠ twoReq := fun g => b.familyResidual.2.2 (k.trans g.symm)
    simp [V,l,Ne.symm u,Ne.symm v]
  rw [← size]
  apply Finset.card_le_card
  intro y hy
  simp only [V,Finset.mem_insert,Finset.mem_singleton] at hy
  rcases hy with rfl|rfl|rfl
  · exact Finset.mem_image.mpr ⟨(d,body),by simp [R5KFairSelect.four],h⟩
  · exact Finset.mem_image.mpr ⟨(d,family),by simp [R5KFairSelect.four],k⟩
  exact Finset.mem_image.mpr ⟨(d,param),by simp [R5KFairSelect.four],rfl⟩
end R5KFairSelect
