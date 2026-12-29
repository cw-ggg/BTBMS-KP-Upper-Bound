import OrdinalBridge.Cap.ReachControl

/-! Construct each copied local branch below the same pair of witnesses. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Reach
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section
variable {δ : ℕ → ℕ}
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j t u a b h : ℕ} {C : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ}
variable {m P o F H : Key} {d c i : ℕ}
variable {β : Ordinal.{0}}

structure ScalePair (L : ℕ → ℕ → Prop) (q : ℕ) (ρ δ : ℕ → ℕ) : Prop where
  low : Scale L q ρ
  below : ∀ i j, L (ρ i) (δ j)
  rise : ∀ {i j}, i < j → L (δ i) (δ j)

def Carry (δ : ℕ → ℕ) (W : Static L ((· < ·) : X → X → Prop)) (k q : ℕ) (ρ : ℕ → ℕ) (i : ℕ)
    (C : Env X) (x z : X) (m : Key) (t : ℕ) (V : Diagram) :=
  ∃ T y, Seat δ W k q ρ x m t y T V ∧ Below T z ∧ W.edge (δ i) y z ∧ All W C (insert x T)

variable (r : ScalePair L q ρ δ) (e : W.edge (δ (i+1)) z v) (gz : Fits W C z)
include r e gz

theorem Carry.more (s : Carry δ W k q ρ i C x z m t V)
    (g : Global m t V.length o B ∨ ∃ P a b d, Use m P a b d ∧ Local P a b d t V.length o B) :
    Carry δ W k q ρ i C x z o (V.length+1) (V ++ B) := by
  obtain ⟨T,y,s,b,p,all⟩ := s
  obtain ⟨a,ga,az⟩ := send e (r.rise (Nat.lt_succ_self _)) (C:=(C.guard (δ i) y).more T)
    (Fits.more.mpr ⟨Fits.guard.mpr ⟨gz,p⟩,b⟩)
  obtain ⟨l,ia⟩ := Fits.more.mp ga
  obtain ⟨gc,ya⟩ := Fits.guard.mp l
  have yq := r.low.floor (W.weaken ya (r.below 0 _))
  have f : Layer δ W k q ρ m t V.length y a {a} B o := by
    rcases g with h|⟨P,b,c,d,use,loc⟩
    · exact .tip h yq
    exact .knot use loc (W.weaken ya (r.below _ _)) yq
  refine ⟨_,_,s.push f ia,Finset.forall_mem_union.mpr ⟨b,by simpa using W.valid az⟩,az,?_⟩
  rw [←Finset.insert_union];exact Finset.forall_mem_union.mpr ⟨all,by simpa⟩

theorem Carry.insert (s : Carry δ W k q ρ i C x z m t V) (ent : Entry m t a b V.length o) (j : ℕ) (ji : j < i) :
    Carry δ W k q ρ i C x z o (V.length+1) (V ++ full a b V.length j) := by
  obtain ⟨T,y,s,b,p,all⟩ := s
  obtain ⟨u,w,gu,gw,uw,wz⟩ := Higher.pair e (r.rise (Nat.lt_succ_self _)) (C:=(C.guard (δ i) y).more T)
    (Fits.more.mpr ⟨Fits.guard.mpr ⟨gz,p⟩,b⟩)
  have yu := (Fits.guard.mp (Fits.more.mp gu).1).2
  have l : W.edge (δ (j+1)) u w := by
    rcases (show j+1 ≤ i from ji).eq_or_lt with h|h
    · rwa [h]
    exact W.weaken uw (r.rise h)
  have st := s.push (.bundle ent (W.weaken yu (r.rise ji)) l (W.weaken yu (r.below _ _))
    (r.low.floor (W.weaken yu (r.below 0 _))) (r.low.floor (W.weaken uw (r.below 0 _)))) (Fits.more.mp gu).2
  refine ⟨_,_,st,Finset.forall_mem_union.mpr ⟨b,by simp [W.valid (W.trans uw wz),W.valid wz]⟩,W.trans uw wz,?_⟩
  rw [←Finset.insert_union]
  exact Finset.forall_mem_union.mpr ⟨all,by simp [(Fits.guard.mp (Fits.more.mp gu).1).1,(Fits.guard.mp (Fits.more.mp gw).1).1]⟩

def stem (a b u : ℕ) : ℕ → Diagram
  | 0 => [⟨1,[a,b,u+1],[]⟩]
  | j+1 => full a b u j

theorem Carry.start (s : Carry δ W k q ρ i C x z m t V) (ent : Entry m t a b V.length o) :
    Carry δ W k q ρ i C x z o (V.length+1) (V ++ stem a b V.length i) := by
  cases i with
  | zero =>
    cases ent with
    | global => exact s.more r e gz (.inl (.first _))
    | localAt _ use => exact s.more r e gz (.inr ⟨_,_,_,_,use,.one _⟩)
  | succ j => exact s.insert r e gz ent j (Nat.lt_succ_self _)

theorem Carry.duo (s : Carry δ W k q ρ i C x z o (u+1) V) (ent : Entry m t a b u o)
    (len : V.length+1=pin u i) :
    ∃ D : Key, Carry δ W k q ρ i C x z (D.add (pin u i) (pin u i+1) (pin u i+1)) (pin u i+1)
      (V ++ Reach.duo a b u i) := by
  have h : u+1 < pin u i := by unfold pin;omega
  cases ent with
  | global =>
    have s₁ := s.more r e gz (.inl (.pair _ _ (by omega)))
    rw [len] at s₁
    have s₂ := s₁.more r e gz (.inl (.triple _ _ _ h))
    simp only [List.length_append,List.length_singleton,len,List.append_assoc,List.singleton_append] at s₂
    exact ⟨_,s₂⟩
  | @localAt M P a b _ use =>
    have s₁ := s.more r e gz (.inr ⟨P,a,_,u+1,Sub.refl _,.two _ _⟩)
    rw [len] at s₁
    have s₂ := s₁.more r e gz (.inr ⟨P,a,_,u+1,Sub.refl _,.three _ _ h⟩)
    simp only [List.length_append,List.length_singleton,len,List.append_assoc,List.singleton_append] at s₂
    exact ⟨_,s₂⟩

theorem Carry.bare (s : Carry δ W k q ρ i C x z m t V) (l : V.length=u) (ent : Entry m t a b u o) :
    ∃ D : Key, Carry δ W k q ρ i C x z (D.add (pin u i) (pin u i+1) (pin u i+1)) (pin u i+1)
      (V ++ Reach.bare a b u i) := by
  subst u
  have h := s.start r e gz ent
  have len : (V ++ stem a b V.length i).length + 1 = pin V.length i := by
    cases i with
    | zero => rw [List.length_append];rfl
    | succ i => rw [List.length_append,stem,full_len];unfold pin;omega
  have g := h.duo r e gz ent len
  rw [List.append_assoc] at g
  cases i <;> exact g

theorem Carry.runs (s : Carry δ W k q ρ i C x z (m.add c (c+1) (c+1)) (c+1) V)
    (l : V.length=c+1) (N : ℕ) : ∃ o t, Carry δ W k q ρ i C x z o t (V ++ runRows i c N) := by
  induction N generalizing m V c with
  | zero => rw [runRows,List.append_nil];exact ⟨_,_,s⟩
  | succ N ih =>
    obtain ⟨D,h⟩ := s.bare r e gz l (.localAt _ (Sub.refl _))
    rw [runRows,←List.append_assoc]
    exact ih h (by rw [List.length_append,bare_len];unfold pin;omega)

#print axioms Carry.insert
#print axioms Carry.bare
#print axioms Carry.runs
end
end OrdinalBridge.TbmsLower.Higher.Multi.Reach
