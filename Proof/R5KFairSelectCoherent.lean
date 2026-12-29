import R5KFairSelectRaw

/-! A single address assignment for every finite menu on the original tree. -/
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

def marked (t : Task F Q) (o : OrderD) (ρ : Valuation) (i L m : ℕ) (w : World) (s : Site) :=
  Clash t.2 o ρ Q t.1 i L w ∧
  (LocalGuard t.2 o ρ Q t.1 i L m w → ∃ τ, OnSite t.2 o ρ Q t.1 i L w s τ) ∧
  (t.2 = R5KFairRegular.B → ∃ τ, Actual R5KFairRegular.B o ρ Q t.1 i L w s τ)

theorem used {α : Type} {a c : α} {Γ : List (N α)} (d : Tree F a c Γ) (p : Formula) (r : List Bool) :
    R5KFairRegular.Used p d ↔ ∃ b, (b,p) ∈ sites d r := by
  induction d generalizing r <;> simp [R5KFairRegular.Used,sites,exists_or] at *
  all_goals first | solve_by_elim | (apply or_congr <;> solve_by_elim)

theorem mark (budget : width Q m ≤ L) (b : Blocked o ρ Q T i L m w) {t : Task F Q} (j : t ∈ T) :
    ∃ s ∈ sites t.1 [], marked t o ρ i L m w s := by
  by_cases h : LocalGuard t.2 o ρ Q t.1 i L m w
  · obtain ⟨s,τ,k⟩ := b.hit t j h
    refine ⟨s,k.mem,b.runs t j,(fun _ => ⟨τ,k⟩),fun eq => ?_⟩
    rw [eq] at k
    exact ⟨τ,k.mem,⟨k.data.mem,k.data.base,k.data.cap,k.data.ready,rfl⟩,k.obs,k.root,k.path⟩
  by_cases eq : t.2 = R5KFairRegular.B
  · have c := b.runs t j
    rw [eq] at c
    obtain ⟨s,τ,y⟩ := Regular.actual_reg c (b.common.2 _) (b.common.1.lower (by unfold bank fuel; omega))
      (by unfold width at budget; omega)
    exact ⟨s,y.mem,b.runs t j,(fun k => (h k).elim),fun _ => ⟨τ,y⟩⟩
  obtain ⟨_,_,_,u⟩ := R5KFairRegular.locate t.1
  obtain ⟨r,j'⟩ := (used t.1 _ []).mp u.used
  exact ⟨_,j',b.runs t j,(fun k => (h k).elim),fun k => (eq k).elim⟩

/-- Even the initial edge is fixed before this address function is chosen. -/
theorem exact_edge (F : Set Formula) (budget : width Q m ≤ L) {p v : D} (l : p < v)
    (e : Edge (bank L (fuel L m + 9)) p.val v.val) (hi : Inc o v < rank Q i) :
    ∃ addr : Task F Q → Site, ∀ T : Finset (Task F Q), (∀ t ∈ T, Fits m t) →
      ∃ w, Started o Q i L (fuel L m) (single i p v l) w ∧
        ∀ t ∈ T, addr t ∈ sites t.1 [] ∧ marked t o (rank Q) i L m w (addr t) := by
  let base := fun (_ : ℕ) w => Started o Q i L (fuel L m) (single i p v l) w
  let test := fun w (t : Task F Q) s => Fits m t → s ∈ sites t.1 [] ∧ marked t o (rank Q) i L m w s
  have exp (n : ℕ) (S : Finset (Task F Q)) : ∃ w, base n w ∧
      ∀ t ∈ S, ∃ a ∈ sites t.1 [], test w t a := by
    obtain ⟨w,start,b⟩ := (edge (T := S.filter (Fits m)) (fun _ j => (Finset.mem_filter.mp j).2)
      budget l e).mp hi
    refine ⟨w,start,fun t j => ?_⟩
    by_cases a : Fits m t
    · obtain ⟨s,r,k⟩ := mark budget b (Finset.mem_filter.mpr ⟨j,a⟩)
      exact ⟨s,r,fun _ => ⟨r,k⟩⟩
    obtain ⟨_,_,_,u⟩ := R5KFairRegular.locate t.1
    obtain ⟨r,j'⟩ := (used t.1 _ []).mp u.used
    exact ⟨_,j',fun k => (a k).elim⟩
  obtain ⟨addr,_,r⟩ := compact _ base (fun _ _ _ _ h => h) test exp
  refine ⟨addr,fun T h => ?_⟩
  obtain ⟨w,j,k⟩ := r 0 T
  exact ⟨w,j,fun t b => k t b (h t b)⟩

/-- A fresh edge and width may be used for each finite experiment. -/
def Trial (o : OrderD) (Q : Declared.Order) (i M : ℕ) (x : ℕ × ℕ × World) :=
  M ≤ x.1 ∧ width Q x.2.1 ≤ x.1 ∧ ∃ (p v : D) (l : p < v), v < graph.a ∧
    Edge (bank x.1 (fuel x.1 x.2.1 + 9)) p.val v.val ∧
    Started o Q i x.1 (fuel x.1 x.2.1) (single i p v l) x.2.2

structure Coherent (o : OrderD) (Q : Declared.Order) (i : ℕ) (addr : Task F Q → Site) : Prop where
  mem : ∀ t, addr t ∈ sites t.1 []
  play : ∀ M (T : Finset (Task F Q)), ∃ x, Trial o Q i M x ∧
    ∀ t ∈ T, Fits x.2.1 t ∧ marked t o (rank Q) i x.1 x.2.1 x.2.2 (addr t)

theorem coherent (F : Set Formula) (h : Inc o graph.a ≤ rank Q i) :
    ∃ addr : Task F Q → Site, Coherent o Q i addr := by
  letI := o
  let test := fun (x : ℕ × ℕ × World) (t : Task F Q) s =>
    Fits x.2.1 t ∧ marked t o (rank Q) i x.1 x.2.1 x.2.2 s
  have exp (M : ℕ) (S : Finset (Task F Q)) : ∃ x, Trial o Q i M x ∧
      ∀ t ∈ S, ∃ a ∈ sites t.1 [], test x t a := by
    let size := fun t : Task F Q => t.1.budget
    let m := S.sup size
    have fit : ∀ t ∈ S, Fits m t := by
      intro t j
      have b : t.1.budget ≤ m := Finset.le_sup (f := size) j
      exact ⟨t.1.bounds.2.1.trans_le b,t.1.bounds.2.2.trans_le b⟩
    let L := max M (width Q m)
    obtain ⟨p,v,l,sm,e⟩ := graph.pair (bank L (fuel L m + 9))
    have high : Inc o v < rank Q i := lt_of_lt_of_le ((Ordinal.typein_lt_typein _).mpr sm) h
    obtain ⟨w,start,b⟩ := (edge fit (le_max_right ..) l e).mp high
    refine ⟨(L,m,w),⟨le_max_left ..,le_max_right ..,p,v,l,sm,e,start⟩,fun t j => ?_⟩
    obtain ⟨s,r,k⟩ := mark (le_max_right ..) b j
    exact ⟨_,r,fit t j,k⟩
  obtain ⟨addr,r,k⟩ := compact _ (Trial o Q i) (fun _ _ _ l t => ⟨l.trans t.1,t.2⟩) test exp
  exact ⟨addr,r,k⟩

/-- A single assignment on each selected branch works for all smaller
permitted widths at once. No stability assumption on the guard is used. -/
theorem narrower {s : Site} {τ : ℕ → Obj} {U : ℕ}
    (a : OnSite B o ρ Q d i U w s τ) (ht : d.height+1 < m) (cut : d.cuts < m)
    (bud : width Q m ≤ L) (le : L ≤ U) (pay : Pay w (bank L (fuel L m))) :
    OnSite B o ρ Q d i L w s τ := by
  have j := (project a.mem a.data a.obs a.root a.path ht cut bud pay a.obs.1.lose le_rfl
    (by unfold bank; omega) (stay ..)).2
  rwa [shift_id,id_comp] at j

end R5KFairSelect
