import R5KFairSimultaneousLocal

/-! Minimality refers to derivability by the original tree calculus over a
specified finite stock. No new cut or extra source leaf is introduced. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairSimultaneous
open R5KFairAudit R5KFairAxioms R5KFairCompile R5KLogic R5KLowerGap
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic
open scoped Classical
variable {F G : Set Formula} {α : Type} {a c : α} {Γ : List (N α)} {Q : Declared.Order}

theorem restrictTree (d : Tree F a c Γ) (r : List Bool) (h : ∀ s ∈ sites d r, s.2 ∈ G) :
    Prov G a c Γ := by
  induction d generalizing r with
  | ident A => exact ⟨.ident A⟩
  | refl a => exact ⟨.refl a⟩
  | subst j k => exact ⟨.subst j k⟩
  | source p _ b t => exact ⟨.source p (h (r,p) (by simp [sites])) b t⟩
  | good => exact ⟨.good⟩
  | test t => exact ⟨.test t⟩
  | weak s _ ih => exact (ih r (by rwa [sites] at h)).wk s
  | both _ _ ih jh | cut _ _ _ ih jh =>
    rw [sites] at h
    obtain ⟨d⟩ := ih (false::r) (fun s j => h s (Finset.mem_union_left _ j))
    obtain ⟨e⟩ := jh (true::r) (fun s j => h s (Finset.mem_union_right _ j))
    first | exact ⟨.both d e⟩ | exact ⟨.cut _ d e⟩
  | left _ ih | right _ ih | ex _ _ ih | all _ ih =>
    obtain ⟨d⟩ := ih r (by rwa [sites] at h)
    first | exact ⟨.left d⟩ | exact ⟨.right d⟩ | exact ⟨.all d⟩ | exact ⟨.ex _ d⟩

structure Essential (Q : Declared.Order) (F : Set Formula) : Prop where
  finite : F.Finite
  trueSource : F ⊆ Source.theory
  proof : Prov F false true [goal Q]
  necessary : ∀ G ⊆ F, Prov G false true [goal Q] → F ⊆ G

theorem minimize_source (fin : F.Finite) (sub : F ⊆ Source.theory)
    (pr : Prov F false true [goal Q]) : ∃ G ⊆ F, Essential Q G := by
  let P := fun s : Finset Formula => Prov (↑s) false true [goal Q]
  let U := fin.toFinset.powerset.filter P
  have ne : U.Nonempty := ⟨fin.toFinset,Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr le_rfl,by simpa [P] using pr⟩⟩
  obtain ⟨T,j,k⟩ := Finset.exists_min_image U Finset.card ne
  obtain ⟨s,c⟩ := Finset.mem_filter.mp j
  have le := Finset.mem_powerset.mp s
  have sub' : (↑T : Set Formula) ⊆ F := fun _ h => fin.mem_toFinset.mp (le h)
  refine ⟨T,sub',T.finite_toSet,sub'.trans sub,c,fun G l p => ?_⟩
  have f := T.finite_toSet.subset l
  have g : f.toFinset ⊆ T := fun _ h => l (f.mem_toFinset.mp h)
  have b := k f.toFinset (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (g.trans le),by simpa [P] using p⟩)
  have e := Finset.eq_of_subset_of_card_le g b
  rw [← e,Set.Finite.coe_toFinset]

theorem Essential.indispensable (h : Essential Q F) {p : Formula} (j : p ∈ F) :
    ¬Prov (F \ {p}) false true [goal Q] := by
  intro pr
  exact (h.necessary _ Set.sdiff_subset pr j).2 rfl

theorem Essential.occurs (h : Essential Q F) (d : Tree F false true [goal Q])
    {p : Formula} (j : p ∈ F) : ∃ r, (r,p) ∈ sites d [] := by
  by_contra! miss
  apply h.indispensable j
  apply restrictTree d []
  intro s m
  have aux : ∀ {α : Type} {a c : α} {Γ : List (N α)} (e : Tree F a c Γ) (r : List Bool),
      s ∈ sites e r → s.2 ∈ F := by
    intro α a c Γ e r
    induction e generalizing r <;> simp only [sites,Finset.mem_singleton,Finset.mem_union]
    all_goals first | simp | grind
  exact ⟨aux d [] m,fun e => miss s.1 (by rwa [← show s.2 = p from e])⟩
end R5KFairSimultaneous
