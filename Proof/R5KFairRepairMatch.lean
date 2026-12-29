import R5KFairRepairGap
set_option autoImplicit false
noncomputable section
namespace R5KFairRepair
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobilePairs R5KFairCutTrace
open R5KFairMobile (Point Pairs om)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairAudit R5KFairSimultaneous
open R5KFairMobilePairs.Raw
variable {η ξ : ℕ → U} {p : Formula} {n : ℕ} {b : Pairs} {x y : U}

theorem answer (m : Matrix true p) (h : Match n b) (d : size p ≤ n)
    (e : ∀ i, Carries b (η i) (ξ i)) (a : Carries b x y) :
    Real (update η 0 x) p ↔ Real (update ξ 0 y) p := by
  have t := congruent (σ:=update η 0 x) (δ:=update ξ 0 y) (tr id true p) h d (by
    intro i _; by_cases l : i = 0
    · subst i; simpa using a
    rw [update_of_ne l,update_of_ne l]; exact e _)
  simpa only [tr_real (HeadBackground.weaken m) _ _ (fun _ _ => False),comp_id] using t

def basics (η : ℕ → U) (p : Formula) := {j | base j ∈ picked η p}

theorem basic_eq (m : Matrix true p) (h : Match n b) (d : size p ≤ n)
    (e : ∀ i, Carries b (η i) (ξ i)) : basics η p = basics ξ p := by
  ext i
  have k : Carries b (base i) (base i) := ⟨id,(by intro _ l; cases l),rfl⟩
  exact and_congr (h.atomic k (e 1)).2 (answer m h d e k)

theorem old_eq (r : basics η p = basics ξ p) : OldHard (picked η p) ↔ OldHard (picked ξ p) := by
  have t (j) : base j ∈ picked η p ↔ base j ∈ picked ξ p := Set.ext_iff.mp r j
  simp only [OldHard,basicErrors,t]

/-- Pull back the entire finite error set along with the proposed column.
Only one further move is needed to test a fresh input. -/
theorem transfer (m : Matrix true p) (h : Match n b) (d : size p + 2 ≤ n)
    (e : ∀ i, Carries b (η i) (ξ i)) (a : Carries b x y) (g : Guard η p x) : Guard ξ p y := by
  classical
  refine ⟨(h.atomic a (e 1)).2.mp g.1,mt (answer m h (by omega) e a).mpr g.2.1,?_⟩
  intro z no fin
  obtain ⟨t,sub,j,k⟩ := (h.symm.lower d).many (z :: fin.toFinset.toList)
  obtain ⟨u,r,_⟩ := k z List.mem_cons_self
  have pull (w : ↥(errors ξ p z)) : ∃ v, Carries t w.val v := by
    obtain ⟨v,o,_⟩ := k w.val (by simp [w.property])
    exact ⟨v,o⟩
  choose f q using pull
  have few := fin.fintype
  apply g.2.2 u (mt (j.atomic ((R5KFairCutTrace.reverse h a).sub sub) r).2.mpr no)
  apply (Set.finite_range f).subset
  intro v err
  obtain ⟨s,w,l,o,wv,_⟩ := j.symm.extend v
  have next (i) : Carries s (η i) (ξ i) :=
    (R5KFairCutTrace.reverse j ((R5KFairCutTrace.reverse h (e i)).sub sub)).sub l
  have hit : w ∈ errors ξ p z := by
    refine ⟨(o.atomic wv (next 1)).2.mp err.1,fun eq => err.2 ?_⟩
    rw [(o.atomic wv ((R5KFairCutTrace.reverse j r).sub l)).2,answer m o le_rfl next wv,eq]
  exact ⟨⟨w,hit⟩,(o.atomic ((R5KFairCutTrace.reverse j (q ⟨w,hit⟩)).sub l) wv).1.mpr rfl⟩

end R5KFairRepair
