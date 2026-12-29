import R5KFairMobileUnionReplay
set_option autoImplicit false
noncomputable section
namespace R5KFairMobileUnion
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobile
open R5KLowerRestart.FairRun (X graph)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairAudit R5KFairSimultaneous R5KFairSelect
variable {α : Type} {w v u : World} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {i L m k n q : ℕ} {f g : X → X} {x : X} {A : N α} {σ : α → U} {τ : α → Obj}
  {a c : α} {F : Set Formula} {Γ : List (N α)} {s : Site} {r : List Bool}
variable {η : ℕ → U} {p : Formula} {d : Tree F a c Γ}

/-- No assumption on Q or a numerical core is needed to establish collection
on the fixed countable domain. The auxiliary paid world is used only here. -/
theorem static_collect (o : OrderD) (m : Matrix true p) (fr : ¬p.free false 3) (η : ℕ → U) :
    Real η (Schema.collect p) := by
  let L := size (Schema.collect p)
  let k := L+14
  obtain ⟨x,v,l,_,j⟩ := graph.pair (bank L k + 1)
  let w : World := ⟨v,{x.val},by simpa using (show x.val < v.val from l),{0},0⟩
  let ρ : Valuation := fun _ => Order.succ (Inc o v)
  have loss : Lose o ρ w := fun _ _ => Order.lt_succ _
  have pay : Pay w (bank L k + 1) := ⟨_,Finset.mem_singleton_self _,j⟩
  obtain ⟨u,f,t,a⟩ := fresh pay (Nat.lt_succ_self _)
  have b : Diagram o ρ L u := install a (by unfold bank k; omega)
  by_contra h
  have n : ¬N.Holds V η (tr id true (Schema.collect p)) := by
    rw [tr_real (R5KFairRegular.matrix (.collect m fr)) η id (fun _ _ => False),comp_id]; exact h
  have neg := b.negative (show size (Schema.collect p) ≤ L from le_rfl) n
  rw [tr_map,comp_id] at neg
  exact collect body_low body_full (loss.down a.lt.le a.same) (a.paid.lower (by unfold bank k; omega))
    (show size (Schema.collect p) ≤ L from le_rfl) fr (ready _ η) neg

theorem failure (o : OrderD) (src : Source.Base p) (no : ¬Real η p) : Failure η p := by
  cases src with
  | ext => exact (no ((Small.spec Small.extension).mpr fun g => ext g)).elim
  | pair => exact .pair (not_and_or.mp (mt pair_iff.mpr no))
  | union =>
    obtain ⟨u,r⟩ := union_set (η 0)
    exact (no ⟨u,by simpa [Small.spec] using r⟩).elim
  | separate m f => exact .sep _ m f ((sep_iff f).mp no)
  | induction m f =>
    apply (no _).elim
    rw [Real,Schema.foundation_real m f]; exact fun step x => wf.induction x step
  | collect m fr => exact (no (static_collect o m fr η)).elim

theorem used_extra (o : OrderD) (src : Source.Base p) (no : ¬Real η p) :
    ∃ j ∈ (tr id true p).params, ¬Basic (η j) := by
  classical
  by_contra! h
  let σ := fun j => if j ∈ (tr id true p).params then η j else base 0
  have eq : tr σ true p = tr η true p := tr_congr true
    (fun i j => if_pos ((support id true p i).mpr ⟨i,j,rfl⟩))
  have bad : ¬Real σ p := by
    have t (ξ : ℕ → U) : N.Holds V id (tr ξ true p) ↔ Real ξ p := by
      rw [tr_real (R5KFairRegular.matrix src) id ξ (fun _ _ => False),id_comp]
    rw [← t,eq,t]; exact no
  obtain ⟨i,r⟩ := (failure o src bad).extraParam
  apply r; unfold σ; split
  · exact h i ‹_›
  exact ⟨0,rfl⟩

theorem enlarge (f : Failure η p) (j : Diagram o ρ L v) (sm : size p ≤ L) :
    Yes R5KFairEnlarge.B o ρ v (tr (code η) true p) := by
  let σ := index.symm ∘ η
  have t : Source.Base p ∧ R5KFairEnlarge.Actual σ p := by
    cases f with
    | pair => exact ⟨.pair,R5KFairEnlarge.pair_actual σ⟩
    | sep _ m fr => exact ⟨.separate m fr,R5KFairEnlarge.sep_actual σ m fr⟩
  have a : N.Holds R5KFairEnlarge.ambient (atom ∘ σ) (tr id true p) := by
    rw [tr_real (R5KFairRegular.matrix t.1) _ _ (fun _ _ => False),comp_id]; exact t.2
  have e := j.columns R5KFairEnlarge.cols _ σ sm a
  rw [tr_map,comp_id] at e; exact e
end R5KFairMobileUnion
