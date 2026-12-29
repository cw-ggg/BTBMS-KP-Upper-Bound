import R5KBandsForceLocal
set_option autoImplicit false
noncomputable section
namespace R5KBandsForce
open OmegaY.PTO OmegaY.PTO.Gap Ordinal R5KWorlds
open R5KFairCompile (D OrderD Inc)
open R5KLowerGap (Valuation Arena J)
open R5KLowerRestart.FairRun (graph)
variable {Q : Declared.Order} {o : OrderD} {W : ℕ → Type}

abbrev Bundle (A : ∀ i, Arena D (W i)) := Σ i, {w : W i // i ∈ (A i).nums w}

def union (A : ∀ i, Arena D (W i)) : Arena D (Bundle A) where
  endAt z := (A z.1).endAt z.2.val
  nums z := (A z.1).nums z.2.val
  pay k z := (A z.1).pay k z.2.val
  tag ρ z := (A z.1).tag ρ z.2.val

variable {A : ∀ i, Arena D (W i)} {ρ : Valuation} {z : Bundle A} {v : W z.1} {k : ℕ}

def lift (p : (A z.1).Next (Inc o) ρ z.2.val v k) : Bundle A :=
  ⟨z.1,v,p.nums z.2.property⟩

theorem move (p : (A z.1).Next (Inc o) ρ z.2.val v k) :
    (union A).Next (Inc o) ρ z (lift (z:=z) p) k := ⟨p.lose,p.paid,p.nums,p.keep⟩

theorem joinRules (r : ∀ i, (A i).Rules (Inc o)) : (union A).Rules (Inc o) where
  accept := by
    intro ρ z k i l p h
    obtain ⟨v,d,t⟩ := (r z.1).accept (w:=z.2.val) (ρ:=ρ) l p h
    exact ⟨_,move (z:=z) d,t⟩
  decide := by
    intro ρ z k a l p h
    obtain ⟨v,d,t⟩ := (r z.1).decide (w:=z.2.val) (ρ:=ρ) (a:=a) l p h
    exact ⟨_,move (z:=z) d,t⟩
  splitAll := by
    intro ρ z k j B l p h a
    obtain ⟨v,d,t⟩ := (r z.1).splitAll (w:=z.2.val) (ρ:=ρ) (A:=B) l p h a
    exact ⟨_,move (z:=z) d,t⟩
  splitImp := by
    intro ρ z k a b l p h g
    obtain ⟨v,d,t⟩ := (r z.1).splitImp (w:=z.2.val) (ρ:=ρ) (a:=a) (b:=b) l p h g
    exact ⟨_,move (z:=z) d,t⟩
  useAll := by
    intro ρ z k j B l p h i a b
    obtain ⟨v,d,t⟩ := (r z.1).useAll (w:=z.2.val) (ρ:=ρ) (A:=B) l p h i a b
    exact ⟨_,move (z:=z) d,t⟩
  useImp := by
    intro ρ z k a b l p h x g
    obtain ⟨v,d,t⟩ := (r z.1).useImp (w:=z.2.val) (ρ:=ρ) (a:=a) (b:=b) l p h x g
    exact ⟨_,move (z:=z) d,t⟩
  member := by
    intro ρ z i l h; exact (r z.1).member (ρ:=ρ) (w:=z.2.val) l h
  truth := by
    intro ρ z b l h; exact (r z.1).truth (ρ:=ρ) (w:=z.2.val) l h
  drop := by
    intro ρ z k l p
    obtain ⟨v,d,t⟩ := (r z.1).drop (w:=z.2.val) (ρ:=ρ) l p
    exact ⟨_,move (z:=z) d,t⟩
  insert := by
    intro ρ z k l p i h
    obtain ⟨v,d,t⟩ := (r z.1).insert (w:=z.2.val) (ρ:=ρ) l p i h
    exact ⟨_,move (z:=z) d,t⟩
  weaken := by
    intro z k j p h; exact (r z.1).weaken (w:=z.2.val) p h

theorem merge (all : ∀ i, Point o Q i) : At o Q 1 := by
  unfold Point at all
  choose W A r c s using all
  refine ⟨_,union A,joinRules r,?_,?_⟩
  · intro ρ j z l p _ h
    exact c z.1 ρ z.2.val z.2.property l p h
  intro p v _ e i
  obtain ⟨w,h,a,b⟩ := s i p v e
  exact ⟨⟨i,w,by rw [a]; simp⟩,h,a,b⟩

#print axioms merge
end R5KBandsForce
