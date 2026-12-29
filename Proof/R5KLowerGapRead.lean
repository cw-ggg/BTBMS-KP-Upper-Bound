import R5KWorldsLift

/-! The numerical part of 乙六 with independent price and endpoint types.
The exclusion supplied by a proof is uniform in the valuation of the game. -/
set_option autoImplicit false
namespace R5KLowerGap
open R5KWorlds NumF R5KCollapse R5KTriple OmegaY.PTO.Gap
noncomputable section
abbrev Valuation := ℕ → Ordinal.{0}
variable {X W : Type} [LinearOrder X]

structure Arena (X W : Type) where
  endAt : W → X
  nums : W → Finset ℕ
  pay : ℕ → W → Prop
  tag : Valuation → W → Bool → NumF → Prop

namespace Arena
variable (B : Arena X W) (o : X → Ordinal.{0})

def losing (ρ : Valuation) (w : W) := ∀ i ∈ B.nums w, o (B.endAt w) < ρ i

structure Next (ρ : Valuation) (w v : W) (k : ℕ) : Prop where
  lose : B.losing o ρ v
  paid : B.pay k v
  nums : B.nums w ⊆ B.nums v
  keep : ∀ {s a}, B.tag ρ w s a → a.depth ≤ 5 → B.tag ρ v s a

/-- Only the rules used by the public numerical formula, at arbitrary valuations. -/
structure Rules : Prop where
  accept : ∀ {ρ w k i}, B.losing o ρ w → B.pay (k+1) w → i ∈ B.nums w →
    ∃ v, B.Next o ρ w v k ∧ B.tag ρ v true (.num i)
  decide : ∀ {ρ w k} {a : NumF}, B.losing o ρ w → B.pay (k+1) w → a.depth ≤ 5 →
    ∃ v, B.Next o ρ w v k ∧ (B.tag ρ v false a ∨ B.tag ρ v true a)
  splitAll : ∀ {ρ w k j A}, B.losing o ρ w → B.pay (k+1) w → B.tag ρ w false (.all j A) →
    j+1 ≤ 5 → ∃ v, B.Next o ρ w v k ∧ ∃ i, B.tag ρ v false (A i)
  splitImp : ∀ {ρ w k a b}, B.losing o ρ w → B.pay (k+1) w → B.tag ρ w false (.imp a b) →
    (imp a b).depth ≤ 5 → ∃ v, B.Next o ρ w v k ∧ B.tag ρ v true a ∧ B.tag ρ v false b
  useAll : ∀ {ρ w k j A}, B.losing o ρ w → B.pay (k+1) w → B.tag ρ w true (.all j A) →
    ∀ i, (A i).depth ≤ j → j ≤ 5 → ∃ v, B.Next o ρ w v k ∧ B.tag ρ v true (A i)
  useImp : ∀ {ρ w k a b}, B.losing o ρ w → B.pay (k+1) w → B.tag ρ w true (.imp a b) →
    B.tag ρ w true a → (imp a b).depth ≤ 5 → ∃ v, B.Next o ρ w v k ∧ B.tag ρ v true b
  member : ∀ {ρ w i}, B.losing o ρ w → B.tag ρ w true (.num i) → i ∈ B.nums w
  truth : ∀ {ρ w p}, B.losing o ρ w → B.tag ρ w true (.test p) → p
  drop : ∀ {ρ w k}, B.losing o ρ w → B.pay (k+1) w →
    ∃ v, B.Next o ρ w v k ∧ B.endAt v < B.endAt w
  insert : ∀ {ρ w k}, B.losing o ρ w → B.pay k w → ∀ i, o (B.endAt w) < ρ i →
    ∃ v, B.Next o ρ w v k ∧ i ∈ B.nums v
  weaken : ∀ {w k j}, B.pay k w → j ≤ k → B.pay j w

def ClosedAt (Q : Declared.Order) (k : ℕ) := ∀ (ρ : Valuation) (i : ℕ) (w : W),
  B.losing o ρ w → B.pay k w → B.tag ρ w true (.num i) → B.tag ρ w true (noneLeast Q) → False

variable {B o} {v : X} {Q : Declared.Order}

theorem read (r : B.Rules o) (inc : StrictMono o) {k : ℕ} (c : B.ClosedAt o Q k)
    (start : ∀ i, ∃ w, B.endAt w = v ∧ B.nums w = {i} ∧ B.pay (k+9) w) :
    Q.otp ≤ Order.succ (o v) := by
  apply point_bound Q
  intro i
  apply le_of_not_gt
  intro hi
  obtain ⟨w,e,a,h⟩ := start i
  have l : B.losing o (rank Q) w := by
    intro j m
    rw [a,Finset.mem_singleton] at m
    rw [e,m]; exact hi
  obtain ⟨_,d,u⟩ := r.accept l h (show i ∈ _ from by simp [a])
  obtain ⟨_,g,neg|pos⟩ := r.decide (a := noneLeast Q) d.lose d.paid le_rfl
  · obtain ⟨_,b,j,f⟩ := r.splitAll g.lose g.paid neg le_rfl
    obtain ⟨_,s,m,t⟩ := r.splitImp b.lose b.paid f (show 4 ≤ 5 by decide)
    obtain ⟨_,h,z,_⟩ := r.splitImp s.lose s.paid t (show 3 ≤ 5 by decide)
    have num := r.member h.lose (h.keep m (Nat.zero_le _))
    obtain ⟨y,lt,eq⟩ := predecessor Q (h.lose j num)
    obtain ⟨_,f,strict⟩ := r.drop h.lose h.paid
    obtain ⟨_,q,member⟩ := r.insert f.lose f.paid y ((inc strict).trans_eq eq.symm)
    have kept := q.keep (f.keep z (show 2 ≤ 5 by decide)) (show 2 ≤ 5 by decide)
    obtain ⟨_,b,a⟩ := r.useAll q.lose q.paid kept y le_rfl (by decide)
    obtain ⟨_,d,i'⟩ := r.accept b.lose b.paid (b.nums member)
    obtain ⟨_,t,z⟩ := r.useImp d.lose d.paid (d.keep a (show 1 ≤ 5 by decide)) i' (show 1 ≤ 5 by decide)
    exact r.truth t.lose z lt
  exact c _ i _ g.lose (r.weaken g.paid (by omega)) (g.keep u (Nat.zero_le _)) pos
end Arena

namespace Ordinary
variable {n L : ℕ} {P : Route n} {o : IsWellOrder P.Name (· < ·)}

def game (o : IsWellOrder P.Name (· < ·)) (L : ℕ) : Arena P.Name (World P) :=
  ⟨World.d, World.A, PaidAt L, fun ρ => H ρ o⟩

theorem next {ρ : Valuation} {w v : World P} {k f} (len : 5 ≤ L) (h : Down ρ o L k w v f) :
    (game o L).Next (index o) ρ w v k :=
  ⟨h.lose,h.pay,h.nums,fun x d => carry h x (d.trans len)⟩

theorem rules (m : Moves P) (len : 5 ≤ L) : (game o L).Rules (index o) where
  accept l p i := by
    obtain ⟨v,_,h,t⟩ := NumF.accept m l p i
    exact ⟨v,next len h,t⟩
  decide l p d := by
    obtain ⟨v,_,h,t⟩ := NumF.decide m l p (d.trans len)
    exact ⟨v,next len h,t⟩
  splitAll l p a d := by
    obtain ⟨v,_,h,t⟩ := NumF.split_all m l p a (d.trans len)
    exact ⟨v,next len h,t⟩
  splitImp l p a d := by
    obtain ⟨v,_,h,t⟩ := NumF.split_imp m l p a (d.trans len)
    exact ⟨v,next len h,t⟩
  useAll l p a i d e := by
    obtain ⟨v,_,h,t⟩ := NumF.use_all m l p a i d (e.trans len)
    exact ⟨v,next len h,t⟩
  useImp l p a b d := by
    obtain ⟨v,_,h,t⟩ := NumF.use_imp m l p a b (d.trans len)
    exact ⟨v,next len h,t⟩
  member l a := Syntax.member m l a (hi _ _) (fun _ => rfl)
  truth l t := NumF.truth m l t
  drop l p := by
    obtain ⟨v,_,h,r,_⟩ := NumF.drop m l p
    exact ⟨v,next len h,r⟩
  insert := by
    intro ρ w k l p i f
    exact ⟨add w i,⟨add_lose l f,p,Finset.subset_insert ..,fun h _ => Syntax.Holds.add_number h i⟩,
      Finset.mem_insert_self ..⟩
  weaken p le := NumF.weaken m le p

open QB QB.History in
theorem closed {Q : Declared.Order} {T : Type} {S : Syntax P T} (m : Moves P) (e : Numerals S)
    {k : ℕ} (t : ∀ i (w : World P), w.S.Nonempty →
      S.Proof w (Z (bank L k)) {(true,e.tag (.num i)),(true,e.tag (noneLeast Q))}) :
    (game o L).ClosedAt (index o) Q k := by
  intro ρ i w l p u b
  have nz : w.S.Nonempty := p.imp (fun _ j => j.1)
  apply (t i w nz).closed m l p
  intro s a j
  rcases Set.mem_insert_iff.mp j with z|z
  · cases z; exact (e.holds_iff _ _ _).mpr u
  cases Set.mem_singleton_iff.mp z
  exact (e.holds_iff _ _ _).mpr b
end Ordinary

#print axioms Arena.read
#print axioms Ordinary.rules
#print axioms Ordinary.closed
end
end R5KLowerGap
