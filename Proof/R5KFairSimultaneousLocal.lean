import R5KFairSimultaneousHistory

/-! Minimal unavoidable sets can be computed propositionally for either
individual occurrences or their projections to source formulas. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairSimultaneous
open R5KFairAudit R5KFairAxioms R5KFairCompile R5KLogic R5KLowerGap
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic
open scoped Classical
variable {F : Set Formula} {B : Body} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {w u : World} {i L m : ℕ} {d : Tree F false true [goal Q]} {s : Site}

def Hit (B : Body) (o : OrderD) (ρ : Valuation) (Q : Declared.Order)
    (d : Tree F false true [goal Q]) (i L m : ℕ) (w : World) (s : Site) :=
  s ∈ sites d [] ∧ ∃ u τ, Data F L u (tr τ true s.2) s τ ∧
    Observed B o ρ Q F i L u (tr τ true s.2) ∧
    ∃ v f, Step o ρ w v L (L+1+m) f ∧ Visit B o ρ Q i L d initial v ∧
      History B o ρ Q i L u s τ d [] initial v

theorem hit_of_challenge (ok : Clean B o ρ Q d i L m w) (h : Challenge B o ρ Q d i L m w) :
    ∃ s, Hit B o ρ Q d i L m w s := by
  obtain ⟨u,A,t,j⟩ := h
  have g := ok u A t j
  obtain ⟨v,f,r,k|⟨a,b⟩⟩ := j
  · obtain ⟨_,_,_,P,x,e,l,p,_,q,_⟩ := k
    exact (g.root P x e l p q).elim
  obtain ⟨s,z,τ,l,h⟩ := extract d g [] a b
  have eq := l.eq
  subst A
  exact ⟨s,z,u,τ,l,t,v,f,r,a,h⟩

theorem Hit.leaf (h : Hit B o ρ Q d i L m w s) :
    ∃ u, Leaf F B o ρ u ∧ Core B o ρ Q i L u ∧ Pay u (bank L (L+1)) := by
  obtain ⟨_,u,τ,z,⟨c,p,_,n,_⟩,_⟩ := h
  exact ⟨u,.source s.2 z.mem z.base τ z.ready n,c,p⟩

theorem Hit.remainder (h : Hit body o ρ Q d i L m w s) : Remainder o Q F L := by
  obtain ⟨_,u,τ,z,⟨c,p,_,n,t⟩,_⟩ := h
  exact ⟨ρ,i,u,s.2,τ,c,p,z.mem,z.base,z.residual,z.cap,z.ready,n,t⟩

variable {β : Type} {adm : Body → Prop} {hit : Body → β → Prop} {S : Finset β}

def Covers (adm : Body → Prop) (hit : Body → β → Prop) (S : Finset β) :=
  ∀ B, adm B → ∃ x ∈ S, hit B x

structure Minimal (adm : Body → Prop) (hit : Body → β → Prop) (S : Finset β) : Prop where
  covers : Covers adm hit S
  isolate : ∀ x ∈ S, ∃ B, adm B ∧ hit B x ∧ ∀ y ∈ S, hit B y → y = x

theorem minimize (h : Covers adm hit S) : ∃ T ⊆ S, Minimal adm hit T := by
  let U := S.powerset.filter (Covers adm hit)
  have ne : U.Nonempty := ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl,h⟩⟩
  obtain ⟨T,j,k⟩ := Finset.exists_min_image U Finset.card ne
  obtain ⟨s,c⟩ := Finset.mem_filter.mp j
  have sub := Finset.mem_powerset.mp s
  refine ⟨T,sub,c,fun x l => ?_⟩
  have n : ¬Covers adm hit (T.erase x) := fun e =>
    (Finset.card_erase_lt_of_mem l).not_ge (k _ (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset x T).trans sub),e⟩))
  unfold Covers at n
  push Not at n
  obtain ⟨B,b,a⟩ := n
  have only : ∀ y ∈ T, hit B y → y = x := fun y m t => by
    by_contra d
    exact a y (Finset.mem_erase.mpr ⟨d,m⟩) t
  obtain ⟨y,m,t⟩ := c B b
  exact ⟨B,b,only y m t ▸ t,only⟩

/-- Even if each label can be avoided in isolation, two admissible bodies
then have disjoint sets of hits on T. No admissible body can refine both. -/
theorem Minimal.conflict (h : Minimal adm hit S) (a : adm body)
    (one : ∀ x ∈ S, ∃ B, adm B ∧ ¬hit B x) :
    ∃ B C, adm B ∧ adm C ∧ (∀ x ∈ S, hit B x → ¬hit C x) ∧
      ¬∃ D, adm D ∧ ∀ x ∈ S, hit D x → hit B x ∧ hit C x := by
  obtain ⟨x,j,_⟩ := h.covers body a
  obtain ⟨B,b,_,t⟩ := h.isolate x j
  obtain ⟨C,c,n⟩ := one x j
  have e : ∀ y ∈ S, hit B y → ¬hit C y := fun y m r => (t y m r).symm ▸ n
  refine ⟨B,C,b,c,e,?_⟩
  rintro ⟨D,d,k⟩
  obtain ⟨y,m,r⟩ := h.covers D d
  exact e y m (k y m r).1 (k y m r).2

def Marked (label : Site → β) (o : OrderD) (ρ : Valuation) (Q : Declared.Order)
    (d : Tree F false true [goal Q]) (i L m : ℕ) (w : World) (B : Body) (x : β) :=
  ∃ s, label s = x ∧ Hit B o ρ Q d i L m w s

def Barrier [DecidableEq β] (label : Site → β) (o : OrderD) (ρ : Valuation) (Q : Declared.Order)
    (d : Tree F false true [goal Q]) (i L m : ℕ) (w : World) (S : Finset β) :=
  S ⊆ (sites d []).image label ∧
  Minimal (fun B => Clean B o ρ Q d i L m w) (Marked label o ρ Q d i L m w) S

theorem barrier [DecidableEq β] (label : Site → β) (all : ∀ B, Challenge B o ρ Q d i L m w) :
    ∃ S, Barrier label o ρ Q d i L m w S := by
  apply minimize
  intro B ok
  obtain ⟨s,h⟩ := hit_of_challenge ok (all B)
  exact ⟨_,Finset.mem_image.mpr ⟨s,h.1,rfl⟩,s,rfl,h⟩

theorem Barrier.standard [DecidableEq β] {label : Site → β} (h : Barrier label o ρ Q d i L m w S) :
    ∃ s, label s ∈ S ∧ Hit body o ρ Q d i L m w s := by
  obtain ⟨_,j,s,rfl,t⟩ := h.2.covers body (clean d)
  exact ⟨s,j,t⟩

theorem Barrier.formulas {S' : Finset Formula} (h : Barrier Prod.snd o ρ Q d i L m w S') :
    ∀ p ∈ S', p ∈ F ∧ Source.Base p ∧ Residual p ∧ size p ≤ L := by
  intro p j
  obtain ⟨_,_,⟨_,rfl,_,_,_,z,_⟩,_⟩ := h.2.isolate p j
  exact ⟨z.mem,z.base,z.residual,z.cap⟩
end R5KFairSimultaneous
