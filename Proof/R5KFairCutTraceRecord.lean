import R5KFairCutTraceRigid
set_option autoImplicit false
noncomputable section
namespace R5KFairCutTrace
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobilePairs
open R5KFairMobile (Point Pairs Board startBoard om)
open R5KLowerRestart.FairRun (X graph)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairAudit R5KFairSimultaneous R5KFairSelect
open R5KWorlds (rank)
variable {α : Type} {w v u : World} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {i L m k n q : ℕ} {f g : X → X} {x : X} {A : N α} {σ : α → U} {τ : α → Obj}
  {a c : α} {F : Set Formula} {Γ : List (N α)} {s : Site} {r : List Bool}
variable {η ξ : ℕ → U} {δ : ℕ → Obj} {d : Tree F false true [goal Q]}

def Obstruction (s : Site) (η : ℕ → U) := ∃ p, s.2 = sep p ∧ Matrix true p ∧ ¬p.free false 2 ∧
  (picked η p).Infinite ∧ Gap (picked η p)

theorem Path.obstruction (o : OrderD) (h : Path s η d [] init) : Obstruction s η := by
  have u := only_sep o h.data.2.2.1 h.data.2.2.2
  unfold Obstruction
  generalize s.2 = p at u ⊢
  cases u with
  | sep q m f a => exact ⟨q,rfl,m,f,a.infinite,missing_iff.mp a⟩

theorem Path.used (o : OrderD) (h : Path s η d [] init) :
    ∃ j ∈ (tr id true s.2).params, (η j).val.pts ≠ [] := by
  classical
  by_contra! a
  let σ := fun j => if j ∈ (tr id true s.2).params then η j else base 0
  have eq : tr σ true s.2 = tr η true s.2 := tr_congr true
    (fun i j => if_pos ((support id true s.2 i).mpr ⟨i,j,rfl⟩))
  have bad : ¬Real σ s.2 := by
    have t (ξ : ℕ → U) : N.Holds V id (tr ξ true s.2) ↔ Real ξ s.2 := by
      rw [tr_real (R5KFairRegular.matrix h.data.2.2.1) id ξ (fun _ _ => False),id_comp]
    rw [← t,eq,t]; exact h.data.2.2.2
  have b : ∀ i, Basic (σ i) := by
    intro i; unfold σ; split
    · obtain ⟨n,k⟩ := (Raw.pure_iff (η i).property.1).mp (a i ‹_›)
      exact ⟨n,Subtype.ext k⟩
    exact ⟨0,rfl⟩
  obtain ⟨p,t,m,f,_⟩ := h.obstruction o
  rw [t] at bad; exact bad (basic_sep m f b)

structure RecordAt (o : OrderD) (Q : Declared.Order) (i L : ℕ) (v : World)
    (d : Tree F false true [goal Q]) (s : Site) (η : ℕ → U) : Prop where
  actual : Actual body o (rank Q) Q d i L v s (out η)
  gap : Obstruction s η
  used : ∃ j ∈ (tr id true s.2).params, (η j).val.pts ≠ []

theorem Joint.run (j : Joint o Q i L m w v) (ht : d.height+1 < m) (cut : d.cuts < m)
    (p : Path s η d [] init) : RecordAt o Q i L v d s η := by
  have wd := j.critical.same.width
  unfold R5KFairCompile.width at wd
  have fee : Pay v (bank L (L+1+d.height+1)) := j.critical.same.common.1.lower (by unfold bank fuel; omega)
  have a := replay j.diagram (j.critical.same.common.2 body) p (by omega) (by omega) fee
  exact ⟨a,p.obstruction o,p.used o⟩

/-- The address and the entire closed code are preserved for *each*
closed history, even when its endpoints are different. -/
theorem Joint.exact (j : Joint o Q i L m w v) (ht : d.height+1 < m) (cut : d.cuts < m)
    {o' : OrderD} {i' L' : ℕ} {a b : World}
    (z : Visit body o' ρ Q i' L' d R5KFairCompile.initial a)
    (h : History body o' ρ Q i' L' b s (out η) d [] R5KFairCompile.initial a) :
    RecordAt o Q i L v d s η := j.run ht cut (recover_closed z h)

/-- For a moving code the matching depth may be chosen after the history. -/
theorem Joint.recover (j : Joint o Q i L m w v) (ht : d.height+1 < m) (cut : d.cuts < m)
    {o' : OrderD} {i' L' : ℕ} {a b : World}
    (z : Visit body o' ρ Q i' L' d R5KFairCompile.initial a)
    (h : History body o' ρ Q i' L' b s δ d [] R5KFairCompile.initial a) (n : ℕ) :
    ∃ η, AllLink n b η δ ∧ RecordAt o Q i L v d s η := by
  obtain ⟨η,p,t⟩ := recover_root z h (le_max_left (L'+1) n)
  exact ⟨η,t.next (le_max_right ..),j.run ht cut p⟩

theorem every (z : Visit body o ρ Q i L d R5KFairCompile.initial w)
    (h : History body o ρ Q i L u s δ d [] R5KFairCompile.initial w) (n : ℕ) :
    ∃ η, AllLink n u η δ ∧ Path s η d [] init ∧ Obstruction s η ∧
      (∃ j ∈ (tr id true s.2).params, (read (δ j)).pts ≠ []) ∧
      ∀ j, (δ j).2 ≠ [] → ¬Tiny n (η j) := by
  obtain ⟨η,p,b⟩ := recover_root z h (le_max_left (L+1) n)
  have l := b.next (le_max_right ..)
  refine ⟨η,l,p,p.obstruction o,?_⟩
  obtain ⟨_,q,r⟩ := l.align
  constructor
  · obtain ⟨j,m,a⟩ := p.used o
    obtain ⟨_,_,e⟩ := r j
    exact ⟨j,m,by simpa only [← e,Raw.pts_act,Ne,List.map_eq_nil_iff] using a⟩
  intro j t h
  apply t; rw [← read_names,rigid q (r j) (.inl h)]; exact (fixedFiber (η j)).property.2
end R5KFairCutTrace
