import R5KFairMobileUnionChoice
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
open R5KFairEscape (Cap)
variable {η : ℕ → U} {d : Tree F a c Γ} {P : N (Option α)}

/-- The first nonbasic witness cannot be introduced by a bounded universal.
Its *entire* predecessor set receives positive labels on the same body. -/
structure Block (o : OrderD) (ρ : Valuation) (L : ℕ) (v : World) (σ : α → U)
    (P : N (Option α)) (n : ℕ) : Prop where
  basic : ∀ i, Basic (σ i)
  minimal : First σ P (extra n)
  unbounded : ¬(N.quant false P).SmallN
  cap : P.depth + 1 ≤ L
  universal : No body o ρ v ((N.quant false P).map (code σ))
  witness : No body o ρ v (P.map (code (R5KLogic.extend σ (extra n))))
  earlier : ∀ z, Mem V z (extra n) → Yes body o ρ v (P.map (code (R5KLogic.extend σ z)))

theorem stop (j : Diagram o ρ L v) (h : First σ P (extra n)) (b : ∀ i, Basic (σ i))
    (c : P.depth + 1 ≤ L) : Block o ρ L v σ P n := by
  refine ⟨b,h,?_,c,j.negative (by rwa [N.depth]) (fun a => h.1 (a _)),
    j.negative (by omega) h.1,fun z m => j.mobile _ _ (by omega) (h.2 z m)⟩
  intro a
  cases a with
  | @guard _ _ x D _ =>
    apply h.1
    left
    change ¬Mem V (extra n) (σ x)
    obtain ⟨u,e⟩ := b x; rw [e]; exact id

/-- All earlier eigenobjects on this path are basic. At the first exception
we retain the exact subtree, its history and the payment at the node. -/
noncomputable def Gate (o : OrderD) (ρ : Valuation) (Q : Declared.Order) (i L : ℕ)
    (v : World) (s : Site) (η : ℕ → U) : {α : Type} → {a c : α} → {Γ : List (N α)} →
    Tree F a c Γ → List Bool → (α → U) → Prop
  | _,_,_,_, .weak _ d, r,σ | _,_,_,_, .left d, r,σ | _,_,_,_, .right d, r,σ
  | _,_,_,_, .ex _ d, r,σ => Gate o ρ Q i L v s η d r σ
  | _,_,_,_, .both d e, r,σ | _,_,_,_, .cut _ d e, r,σ =>
    Gate o ρ Q i L v s η d (false::r) σ ∨ Gate o ρ Q i L v s η e (true::r) σ
  | _,_,_,_, @Tree.all _ _ _ _ _ P d, r,σ =>
    (∃ n, Block o ρ L v σ P n ∧
      Visit body o ρ Q i L d (code (R5KLogic.extend σ (extra n))) v ∧
      History body o ρ Q i L v s (code η) d r (code (R5KLogic.extend σ (extra n))) v) ∨
    ∃ n, First σ P (base n) ∧ Gate o ρ Q i L v s η d r (R5KLogic.extend σ (base n))
  | _,_,_,_, _,_,_ => False

theorem crossing (j : Diagram o ρ L v) (z : Core body o ρ Q i L v) (d : Tree F a c Γ)
    (t : Chosen s η d r σ) (sm : σ a = base 0) (lg : σ c = base 1)
    (b : ∀ i, Basic (σ i)) (cap : Cap L Γ) (cut : d.cuts ≤ L)
    (pay : Pay v (bank L (L+1+d.height+1))) : Gate o ρ Q i L v s η d r σ := by
  induction d generalizing r with
  | ident | refl | subst | good | test => simp [Chosen] at t
  | source =>
    obtain ⟨_,_,src,no⟩ := t.path.data
    obtain ⟨i,e⟩ := (failure o src no).extraParam
    rw [Chosen,Path] at t
    obtain ⟨_,_,θ,_,rfl⟩ := t
    exact (e (b _)).elim
  | weak sub d ih =>
    rw [Chosen] at t; rw [Tree.height] at pay; rw [Gate]
    exact ih t.2 sm lg b (fun _ e => cap _ (sub e)) cut (pay.lower (by unfold bank; omega))
  | both d e ih jh | cut _ d e ih jh =>
    rw [Chosen] at t; rw [Tree.height] at pay; rw [Gate]; rw [Tree.cuts] at cut
    rcases t.2 with a|a
    · left
      exact ih a sm lg b (by
        intro A m; rcases List.mem_cons.mp m with rfl|m
        · first | (have h' := cap _ List.mem_cons_self; rw [N.depth] at h'; omega) | omega
        first | exact cap _ (List.mem_cons_of_mem _ m) | exact cap _ m) (by omega) (pay.lower (by unfold bank; omega))
    right
    exact jh a sm lg b (by
      intro A m; rcases List.mem_cons.mp m with rfl|m
      · first | (have h' := cap _ List.mem_cons_self; rw [N.depth] at h'; omega) | (rw [N.depth_dual]; omega)
      first | exact cap _ (List.mem_cons_of_mem _ m) | exact cap _ m) (by omega) (pay.lower (by unfold bank; omega))
  | left d ih | right d ih | ex _ d ih =>
    rw [Chosen] at t; rw [Tree.height] at pay; rw [Gate]
    exact ih t.2 sm lg b (by
      intro A m; rcases List.mem_cons.mp m with rfl|m
      · have h' := cap _ List.mem_cons_self; rw [N.depth] at h'
        first | omega | (rw [N.inst,N.depth_map]; omega)
      exact cap _ (List.mem_cons_of_mem _ m)) cut (pay.lower (by unfold bank; omega))
  | @all _ _ _ Γ P d ih =>
    rw [Chosen] at t; rw [Tree.height] at pay; rw [Gate]
    have h := cap _ List.mem_cons_self
    rw [N.depth] at h
    have c : Cap L (P :: Γ.map (N.map some)) := by
      intro A m; rcases List.mem_cons.mp m with rfl|m
      · omega
      obtain ⟨D,g,rfl⟩ := List.mem_map.mp m
      rw [N.depth_map]; exact cap _ (List.mem_cons_of_mem _ g)
    obtain ⟨y|y,f,t⟩ := t.2
    · right
      refine ⟨y,f,ih t sm lg ?_ c cut (pay.lower (by unfold bank; omega))⟩
      rintro (_|a); exact ⟨y,rfl⟩; exact b a
    obtain ⟨a,p,_⟩ := realize j z d t.path sm lg c cut (pay.lower (by unfold bank; omega))
    exact .inl ⟨y,stop j f b h,a,p⟩
end R5KFairMobileUnion
