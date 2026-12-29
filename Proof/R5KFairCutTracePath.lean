import R5KFairCutTraceDiagram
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

def FalseAt (σ : α → U) (Γ : List (N α)) := ∀ A ∈ Γ, ¬N.Holds V σ A

/-- The chosen valuation has to refute every visited sequent. -/
noncomputable def Path (s : Site) (η : ℕ → U) : {α : Type} → {a c : α} → {Γ : List (N α)} →
    Tree F a c Γ → List Bool → (α → U) → Prop
  | _,_,_,_, @Tree.source _ _ _ _ T p _ _ _, r,σ =>
    FalseAt σ [T] ∧ s = (r,p) ∧ ∃ θ, T = tr θ true p ∧ η = σ ∘ θ
  | _,_,_,Γ@_, .weak _ d, r,σ | _,_,_,Γ@_, .left d, r,σ | _,_,_,Γ@_, .right d, r,σ
  | _,_,_,Γ@_, .ex _ d, r,σ => FalseAt σ Γ ∧ Path s η d r σ
  | _,_,_,Γ@_, .both d e, r,σ | _,_,_,Γ@_, .cut _ d e, r,σ =>
    FalseAt σ Γ ∧ (Path s η d (false::r) σ ∨ Path s η e (true::r) σ)
  | _,_,_,Γ@_, .all d, r,σ => FalseAt σ Γ ∧ ∃ y, Path s η d r (R5KLogic.extend σ y)
  | _,_,_,_, _,_,_ => False

def init (b : Bool) := if b then base 1 else base 0

theorem init_out : out init = R5KFairCompile.initial := by
  funext j
  apply read_inj
  rw [read_out]
  cases j
  · exact read_zero.symm
  exact read_one.symm

theorem out_base {i j : α} (a : σ i = base 0) (c : σ j = base 1) :
    out σ i = atom 0 ∧ out σ j = atom 1 := by
  constructor <;> apply read_inj <;> rw [read_out]
  · rw [a,read_zero]
  rw [c,read_one]

variable {η : ℕ → U} {δ : ℕ → Obj} {d : Tree F a c Γ}

theorem Path.data (h : Path s η d r σ) : s ∈ sites d r ∧ s.2 ∈ F ∧ Source.Base s.2 ∧ ¬Real η s.2 := by
  induction d generalizing r with
  | ident | refl | subst | good | test => simp [Path] at h
  | source p j b _ =>
    rw [Path] at h
    obtain ⟨t,rfl,θ,rfl,rfl⟩ := h
    exact ⟨by simp [sites],j,b,fun e => t _ List.mem_cons_self ((tr_real (R5KFairRegular.matrix b) σ θ _).mpr e)⟩
  | weak _ _ ih | left _ ih | right _ ih | ex _ _ ih => rw [Path] at h; rw [sites]; exact ih h.2
  | all _ ih => rw [Path] at h; rw [sites]; obtain ⟨_,y⟩ := h.2; exact ih y
  | both _ _ ih jh | cut _ _ _ ih jh =>
    rw [Path] at h
    rw [sites,Finset.mem_union]
    rcases h.2 with t|t
    · exact ⟨.inl (ih t).1,(ih t).2⟩
    exact ⟨.inr (jh t).1,(jh t).2⟩

structure AllLink (n : ℕ) (w : World) (σ : α → U) (τ : α → Obj) : Prop where
  align : ∃ b, Board n w b ∧ ∀ j, Aligns b (σ j) (read (τ j))

theorem AllLink.next (h : AllLink n w σ τ) (b : m ≤ n) : AllLink m w σ τ := by
  obtain ⟨t,j,a⟩ := h.align
  exact ⟨t,⟨j.toFit.weaken b,j.zero,j.left,j.right⟩,a⟩

theorem AllLink.move (h : AllLink n w σ τ) (p : Keep w v q f) : AllLink n v σ (shift f ∘ τ) := by
  obtain ⟨t,j,a⟩ := h.align
  exact ⟨_,j.move p,fun i => (a i).move p ((a i).avail j)⟩

theorem AllLink.eigen (h : AllLink (n+1) w σ τ) {z} (a : Avail w z) :
    ∃ y, AllLink n w (R5KLogic.extend σ y) (R5KLogic.extend τ z) := by
  obtain ⟨t,j,r⟩ := h.align
  obtain ⟨y,b,e,b',a'⟩ := back j a
  refine ⟨y,b,b',?_⟩
  rintro (_|b); exact a'; exact (r b).sub e

theorem AllLink.link (h : AllLink n w σ τ) (l : List α) : Link n w l σ τ := by
  obtain ⟨t,j,a⟩ := h.align
  exact ⟨t,j,fun i _ => a i⟩

theorem AllLink.refutes (z : Visit body o ρ Q i L d τ w) (h : AllLink (n+d.height) w σ τ)
    (large : L+1 ≤ n) : FalseAt σ Γ := by
  intro A a t
  exact closed z.1.ready ((h.next (show L+1 ≤ n+d.height by omega)).link _) t z.1.lose
    (z.2.lower (by unfold bank; omega)) (z.1.cap A a) (Nat.lt_succ_of_le (z.1.cap A a)) (z.1.no A a)

theorem recover (d : Tree F a c Γ) (z : Visit body o ρ Q i L d τ w)
    (h : History body o ρ Q i L u s δ d r τ w) (large : L+1 ≤ n)
    (b : AllLink (n+d.height) w σ τ) : ∃ η, Path s η d r σ ∧ AllLink n u η δ := by
  induction d generalizing r w with
  | ident | refl | subst | good | test => simp [History] at h
  | source p j base inst =>
    rw [History] at h
    obtain ⟨rfl,rfl,θ,rfl,rfl⟩ := h
    refine ⟨_,by rw [Path]; exact ⟨AllLink.refutes z b large,rfl,θ,rfl,rfl⟩,?_⟩
    obtain ⟨t,a,e⟩ := (b.next (Nat.le_add_right n _)).align
    exact ⟨t,a,fun i => e (θ i)⟩
  | weak _ d ih =>
    rw [History] at h
    have t := AllLink.refutes z b large
    rw [Tree.height] at b
    obtain ⟨η,k,a⟩ := ih h.1 h.2 (b.next (by omega))
    exact ⟨η,by rw [Path]; exact ⟨t,k⟩,a⟩
  | left d ih | right d ih | ex _ d ih =>
    rw [History] at h
    obtain ⟨_,_,j,v,h⟩ := h
    have t := AllLink.refutes z b large
    rw [Tree.height] at b
    obtain ⟨η,k,a⟩ := ih v h ((b.move j.toKeep).next (by omega))
    exact ⟨η,by rw [Path]; exact ⟨t,k⟩,a⟩
  | both d e ih jh | cut _ d e ih jh =>
    rw [History] at h
    have t := AllLink.refutes z b large
    rw [Tree.height] at b
    obtain ⟨_,_,j,h|h⟩ := h
    · obtain ⟨η,k,a⟩ := ih h.1 h.2 ((b.move j.toKeep).next (by omega))
      exact ⟨η,by rw [Path]; exact ⟨t,.inl k⟩,a⟩
    obtain ⟨η,k,a⟩ := jh h.1 h.2 ((b.move j.toKeep).next (by omega))
    exact ⟨η,by rw [Path]; exact ⟨t,.inr k⟩,a⟩
  | all d ih =>
    rw [History] at h
    obtain ⟨_,_,_,j,a,v,h⟩ := h
    have t := AllLink.refutes z b large
    rw [Tree.height,← Nat.add_assoc] at b
    obtain ⟨y,b'⟩ := (b.move j.toKeep).eigen a
    obtain ⟨η,k,r⟩ := ih v h b'
    exact ⟨η,by rw [Path]; exact ⟨t,y,k⟩,r⟩

theorem recover_root {d : Tree F false true [goal Q]} (z : Visit body o ρ Q i L d R5KFairCompile.initial w)
    (h : History body o ρ Q i L u s δ d [] R5KFairCompile.initial w) (large : L+1 ≤ n) :
    ∃ η, Path s η d [] init ∧ AllLink n u η δ := by
  refine recover d z h large ⟨_,startBoard ..,?_⟩
  intro j
  rw [← init_out,read_out]
  refine ⟨id,?_,Raw.act_eq fun _ _ => rfl⟩
  intro p m; cases j <;> cases m

end R5KFairCutTrace
