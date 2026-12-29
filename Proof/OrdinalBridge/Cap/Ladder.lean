import OrdinalBridge.Cap.WoodRank

/-! Put all finite blocks below the same endpoint of one static model. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Nested
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open Forest (attach After join_eq tail_step)
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j t u a b h : ℕ} {C : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ}
variable {m P o F H : Key} {d c e i : ℕ}
open Marked

def Place (W : Static L ((· < ·) : X → X → Prop)) (k q : ℕ) (ρ : ℕ → ℕ) (j : ℕ)
    (m : Key) (t : ℕ) (V : Diagram) :=
  ∃ x T y, Site W k q ρ x m t y T V ∧ Below T W.p ∧ W.edge j y W.p

variable {n : ℕ}

theorem Place.more (s : Place W k q ρ j m t V) (r : Scale L q ρ) (u : ∀ i, L (ρ i) j) (w : L j n)
    (g : Global m t V.length o B ∨ ∃ P a b d, Use m P a b d ∧ Local P a b d t V.length o B) :
    Place W k q ρ j o (V.length+1) (V ++ B) := by
  obtain ⟨x,T,y,s,b,e⟩ := s
  let C : Env X := ⟨∅,∅,by simp⟩
  obtain ⟨z,gz,zp⟩ := send (W.initial n) w (C:=(C.guard j y).more T)
    (Fits.more.mpr ⟨Fits.guard.mpr ⟨by simp [Fits,C],e⟩,b⟩)
  obtain ⟨l,iz⟩ := Fits.more.mp gz
  have yz := (Fits.guard.mp l).2
  have yq := r.floor (W.weaken yz (u 0))
  have f : Tree W k q ρ m t V.length y z {z} B o := by
    rcases g with a|⟨P,a,b,d,use,loc⟩
    · exact .tip a yq
    exact .knot use loc (W.weaken yz (u _)) yq
  exact ⟨_,_,_,s.push f iz,Finset.forall_mem_union.mpr ⟨b,by simpa using W.valid zp⟩,zp⟩

theorem Place.rungs (s : Place W k q ρ j (m.add c (c+1) (c+1)) (c+1) V) (len : V.length = c+1)
    (r : Scale L q ρ) (u : ∀ i, L (ρ i) j) (w : L j n) (N : ℕ) :
    ∃ o t, Place W k q ρ j o t (V ++ ladder c N) := by
  induction N generalizing V m c with
  | zero => simp only [ladder,List.append_nil];exact ⟨_,_,s⟩
  | succ N ih =>
    have s₁ := s.more r u w (.inr ⟨m,c,c+1,c+1,Sub.refl _,.one _⟩)
    rw [len] at s₁
    have s₂ := s₁.more r u w (.inr ⟨m,c,c+1,c+2,Sub.refl _,.two _ _⟩)
    rw [List.length_append,len,List.length_singleton] at s₂
    have s₃ := s₂.more r u w (.inr ⟨m,c,c+1,c+2,Sub.refl _,.three _ _ (by omega)⟩)
    simp only [List.length_append,len,List.length_singleton,List.append_assoc] at s₃
    rw [ladder,←List.append_assoc]
    exact ih (c:=c+3) (m:=m.add c (c+1) (c+2)) s₃ (by rw [List.length_append,len];rfl)

theorem prepare [IsWellOrder ℕ L] (l : L k q) (r : Scale L q ρ) (u : ∀ i, L (ρ i) j) (w : L j n)
    (ha : R four ≤ typein L j) (W : Static L ((· < ·) : X → X → Prop)) (N : ℕ) :
    ∃ o t, Place W k q ρ j o t (Forest.chain 1 ++ ladder 6 N) := by
  let C : Env X := ⟨∅,∅,by simp⟩
  obtain ⟨x,_,xp⟩ := send (W.initial n) w (C:=C) (by simp [Fits,C])
  obtain ⟨y,z,gy,gz,yz,zp⟩ := pair (W.initial n) w (C:=C.guard j x)
    (Fits.guard.mpr ⟨by simp [Fits,C],xp⟩)
  have kj := _root_.trans l (show L q j by rw [←r.base];exact u _)
  have xy := W.weaken (Fits.guard.mp gy).2 kj
  have xz := W.weaken (Fits.guard.mp gz).2 kj
  have s : Place W k q ρ j blank 0 four :=
    ⟨x,{y,z},x,.base (by decide) ((height yz ha).mono (Finset.subset_insert ..)) (by simp [xy,xz]),
      by simp [Below,W.valid zp,W.valid (W.trans yz zp)],xp⟩
  have s₁ := s.more r u w (.inl (.first _))
  have s₂ := s₁.more r u w (.inl (.pair _ _ (by decide)))
  have s₃ := s₂.more r u w (.inl (.triple _ _ _ (by decide)))
  exact s₃.rungs (c:=6) rfl r u w N

theorem Place.bound [WellFoundedLT X] (s : Place W k q ρ j m t V) (p : Path IBLP.D V)
    (pay : Pays W k epsilon) (l : L k q) (r : Scale L q ρ) (u : ∀ i, L (ρ i) j) :
    R V ≤ typein ((· < ·) : X → X → Prop) W.E := by
  obtain ⟨x,T,y,s,b,e⟩ := s
  have yq := r.floor (W.weaken e (u 0))
  have xe := W.valid (s.high yq)
  have st : Strong W (insert x (T ∪ {W.p})) (R V) := by
    cases s with
    | base _ c _ => exact c.mono (Finset.insert_subset_insert _ Finset.subset_union_left)
    | @push m o t y₀ z S T V B h w i =>

      have a : After W k y T {W.p} [] := by
        refine ⟨Path.ofPrefix List.nil_prefix,⟨?_,by simpa using W.weaken yq l⟩,?_⟩
        · rw [rank_empty,zero_add];exact .one
        simp only [Finset.mem_singleton,forall_eq];exact fun _ ht => b _ (Finset.mem_union_right _ ht)
      rw [Finset.union_assoc]
      simpa only [attach,List.map_nil,List.append_nil] using tree_cost pay l r h w i a (by simpa [attach] using p)
  let C : Env X := ⟨∅,∅,by simp⟩
  apply st.bound (C:=C) (by simp [All,Fits,C])
  intro v hv
  apply (typein_lt_typein _).mpr
  rcases Finset.mem_insert.mp hv with rfl|h
  · exact xe.trans W.lt
  rcases Finset.mem_union.mp h with h|h
  · exact (b _ h).trans W.lt
  rw [Finset.mem_singleton.mp h];exact W.lt

#print axioms prepare
#print axioms Place.bound
end
end OrdinalBridge.TbmsLower.Higher.Multi.Nested
