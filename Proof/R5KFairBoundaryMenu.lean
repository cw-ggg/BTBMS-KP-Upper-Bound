import R5KFairBoundaryHistory

/-! Arbitrary menus at the least jointly paid rank, with a single
address assignment along an unbounded set of prices. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairBoundary
open R5KLowerGap R5KWorlds R5KFairCompile R5KFairAudit R5KFairSelect R5KFairEscape
open R5KFairSimultaneous R5KLogic OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic
open R5KFairLevels (O)
open R5KFairCheckpoint (Charge)
open scoped Classical
variable {F : Set Formula} {o : OrderD} {Q : Declared.Order} {ρ : Valuation}
  {w : World} {i j L m n : ℕ} {s : Site} {τ : ℕ → Obj} {μ : ℕ → O}
  {d : Tree F false true [goal Q]} {T : Finset (Task F Q)}

def Keys (o : OrderD) (Q : Declared.Order) (i n : ℕ) :=
  ∃ σ u, Fold.Flat Q i σ ∧ R5KFairLevels.Pay u n ∧
    ∀ S : Finset ℕ, Tail Q i S → ∀ j ∈ insert i S,
      R5KFairLevels.Core FiniteKeys.emptyB o σ Q j 5 (FiniteKeys.extend u S)

theorem keys (h : Charge o n Q i) : Keys o Q i n := by
  obtain ⟨σ,u,flat,c,p⟩ := FiniteKeys.flatten h
  refine ⟨σ,u,flat,p,?_⟩
  intro S sub j mem
  have a := FiniteKeys.install c flat S sub
  obtain ⟨y,k,r,e,_⟩ := R5KFairLevels.holds.mp a.num
  have m : j ∈ (FiniteKeys.extend u S).A := by
    rcases Finset.mem_insert.mp mem with rfl|t
    · exact R5KFairLevels.member a.lose a.num
    exact Finset.mem_union_right _ t
  exact ⟨a.lose,a.len,R5KFairLevels.holds.mpr ⟨y,k,r,e,fun _ _ z _ => z.nums m⟩,a.bad⟩

structure Scene where
  i : ℕ
  m : ℕ
  L : ℕ
  n : ℕ
  ρ : Valuation
  w : World

structure Live (o : OrderD) (Q : Declared.Order) (x : Scene) : Prop where
  budget : width Q x.m ≤ x.L
  price : bank x.L (fuel x.L x.m) < x.n
  finiteKeys : Keys o Q x.i x.n
  flat : Fold.Flat Q x.i x.ρ
  pay : Pay x.w (x.n-1)
  common : Common o x.ρ Q x.i x.m x.L x.w

structure Played (o : OrderD) (t : Task F Q) (x : Scene) (s : Site) : Prop where
  fit : Fits x.m t
  mark : marked t o x.ρ x.i x.L x.m x.w s
  guarded : LocalGuard t.2 o x.ρ Q t.1 x.i x.L x.m x.w →
    ∃ τ, OnSite t.2 o x.ρ Q t.1 x.i x.L x.w s τ ∧ Shared t.2 o x.ρ Q t.1 x.i x.L x.w s τ
  regular : t.2 = reg → ∃ τ, Shared reg o x.ρ Q t.1 x.i x.L x.w s τ ∧ Regular.Outcome s.2 τ

theorem play {x : Scene} (a : Live o Q x) {t : Task F Q} (fit : Fits x.m t)
    (b : marked t o x.ρ x.i x.L x.m x.w s) : Played o t x s := by
  refine ⟨fit,b,?_,?_⟩
  · intro h
    obtain ⟨τ,c⟩ := b.2.1 h
    have k : Actual t.2 o x.ρ Q t.1 x.i x.L x.w s τ :=
      ⟨c.mem,⟨c.data.mem,c.data.base,c.data.cap,c.data.ready,rfl⟩,c.obs,c.root,c.path⟩
    exact ⟨τ,c,share k a.flat fit a.budget a.common.1⟩
  intro h
  obtain ⟨τ,c⟩ := b.2.2 h
  exact ⟨τ,share c a.flat fit a.budget a.common.1,Regular.outcome c⟩

theorem menu (a : PairAt o n Q i) (fit : ∀ t ∈ T, Fits m t) (budget : width Q m ≤ L)
    (price : bank L (fuel L m) < n) :
    ∃ x, Live o Q x ∧ x.i = i ∧ x.L = L ∧ x.m = m ∧ x.n = n ∧
      (∀ u g, Pass o x.ρ x.w u (n-1) g → Blocked o x.ρ Q T i L m u) ∧
      ∀ t ∈ T, ∃ s ∈ sites t.1 [], Played o t x s := by
  obtain ⟨ρ,w,flat,c,p⟩ := Fold.flatten a.2
  have z : Core emptyB o ρ Q i L w := ⟨c.lose,by unfold width at budget; omega,c.num,c.bad⟩
  obtain ⟨v,f,k,r⟩ := block fit budget (q:=n-1) (by omega) z (p.lower (by omega))
  have b := r _ _ (same k.lose k.paid)
  let x : Scene := ⟨i,m,L,n,ρ,v⟩
  have h : Live o Q x := ⟨budget,price,keys a.1,flat,k.paid,b.common⟩
  refine ⟨x,h,rfl,rfl,rfl,rfl,r,fun t j => ?_⟩
  obtain ⟨s,e,k⟩ := mark budget b j
  exact ⟨s,e,play h (fit t j) k⟩

/-- The predicate can prescribe the marker, price and width in advance. -/
def Recurs (o : OrderD) (Q : Declared.Order) (G : ℕ → ℕ → ℕ → ℕ → Prop)
    (addr : Task F Q → Site) :=
  (∀ t, addr t ∈ sites t.1 []) ∧ ∀ M (T : Finset (Task F Q)),
    ∃ x, Live o Q x ∧ M ≤ x.m ∧ G x.i x.L x.m x.n ∧ ∀ t ∈ T, Played o t x (addr t)

theorem recur (F : Set Formula) {G : ℕ → ℕ → ℕ → ℕ → Prop}
    (h : ∀ M, ∃ i L m n, M ≤ m ∧ G i L m n ∧ PairAt o n Q i ∧ width Q m ≤ L ∧ bank L (fuel L m) < n) :
    ∃ addr : Task F Q → Site, Recurs o Q G addr := by
  let base := fun (M : ℕ) (x : Scene) => Live o Q x ∧ M ≤ x.m ∧ G x.i x.L x.m x.n
  have start (M : ℕ) (T : Finset (Task F Q)) :
      ∃ x, base M x ∧ ∀ t ∈ T, ∃ s ∈ sites t.1 [], Played o t x s := by
    let size := fun t : Task F Q => t.1.budget
    obtain ⟨i,L,m,n,le,g,a,b,p⟩ := h (max M (T.sup size))
    have fit : ∀ t ∈ T, Fits m t := by
      intro t j
      have k : t.1.budget ≤ m := (Finset.le_sup (f:=size) j).trans ((le_max_right ..).trans le)
      exact ⟨t.1.bounds.2.1.trans_le k,t.1.bounds.2.2.trans_le k⟩
    obtain ⟨x,y,rfl,rfl,rfl,rfl,_,k⟩ := menu a fit b p
    exact ⟨x,⟨y,(le_max_left ..).trans le,g⟩,k⟩
  obtain ⟨addr,u,v⟩ := compact _ base (fun _ _ _ l t => ⟨t.1,l.trans t.2.1,t.2.2⟩)
    (fun x t s => Played o t x s) start
  refine ⟨addr,u,fun M T => ?_⟩
  obtain ⟨x,⟨a,b,g⟩,k⟩ := v M T
  exact ⟨x,a,b,g,k⟩

theorem exactMenus (a : Prices o μ) (h : peak μ ≤ Q.otp) (F : Set Formula)
    (L : ℕ → ℕ) (b : ∀ m, width Q m ≤ L m) :
    ∃ addr : Task F Q → Site, Recurs o Q (fun i l m n => l = L m ∧
      n = 15 + bank l (fuel l m) ∧ rank Q i = μ (bank l (fuel l m))) addr := by
  letI := Q.full.wo
  apply recur
  intro m
  let n := bank (L m) (fuel (L m) m)
  obtain ⟨i,e⟩ := Ordinal.typein_surj Q.full.lt ((a.strict n).trans_le (h.trans Q.bound))
  exact ⟨i,L m,m,15+n,le_rfl,⟨rfl,rfl,e⟩,(a.law n _ _).mpr e.ge,b m,by unfold n; omega⟩

def Unbounded (Q : Declared.Order) (D : Set ℕ) :=
  ∀ β < Q.otp, ∃ i ∈ D, β ≤ rank Q i

theorem menus (a : Prices o μ) (h : peak μ ≤ Q.otp) (F : Set Formula)
    {D : Set ℕ} (co : Unbounded Q D) (L : ℕ → ℕ) (b : ∀ m, width Q m ≤ L m) :
    ∃ addr : Task F Q → Site, Recurs o Q (fun i l m n => i ∈ D ∧ l = L m ∧ n = bank l (fuel l m)+1) addr := by
  apply recur
  intro m
  let n := bank (L m) (fuel (L m) m)
  obtain ⟨i,j,k⟩ := co _ ((a.strict n).trans_le h)
  exact ⟨i,L m,m,n+1,le_rfl,⟨j,rfl,rfl⟩,((a.law n _ _).mpr k).lower (by omega),b m,Nat.lt_succ_self n⟩

#print axioms menu
#print axioms exactMenus
#print axioms menus
end R5KFairBoundary
