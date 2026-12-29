import OrdinalBridge.Cap.FruitControl
import OrdinalBridge.Cap.FruitClean

/-! Construct copied local branches using one reflected ordinal index at two fixed levels. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.More
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section
variable {δ : Bands}
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j t u a b h : ℕ} {C : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ}
variable {m P o F H : Key} {d c : ℕ}
variable {β i : Ordinal.{0}} {D : Trail}

structure ScalePair (L : ℕ → ℕ → Prop) (q : ℕ) (ρ : ℕ → ℕ) (δ : Bands) : Prop where
  low : Scale L q ρ
  below : ∀ i, L (ρ i) δ.base
  rise : L δ.base δ.high
  top : L q δ.high

theorem index_point (idx : Index W δ.high z J i) : ∃ w ∈ J, W.edge δ.high z w := by
  let C : Env X := ⟨∅,∅,by simp⟩
  obtain ⟨_,⟨w,m,_⟩,_⟩ := idx.1.step (C:=C) (by simp [All,Fits,C]) (Order.lt_succ i)
  exact ⟨_,m,idx.2 w m⟩

def Carry (δ : Bands) (W : Static L ((· < ·) : X → X → Prop)) (k q : ℕ) (ρ : ℕ → ℕ)
    (C : Env X) (x z : X) (m : Key) (t : ℕ) (V : Diagram) :=
  ∃ T y, Seat δ W k q ρ x m t y T V ∧ Below T z ∧ W.edge δ.base y z ∧ All W C (insert x T)

variable (r : ScalePair L q ρ δ) (idx : Index W δ.high z J i) (gz : All W C (Insert.insert z J))
include r idx gz

theorem Carry.more (s : Carry δ W k q ρ C x z m t V)
    (g : Global m t V.length o B ∨ ∃ P a b d, Use m P a b d ∧ Local P a b d t V.length o B) :
    Carry δ W k q ρ C x z o (V.length+1) (V ++ B) := by
  obtain ⟨T,y,s,b,p,all⟩ := s
  obtain ⟨_,_,e⟩ := index_point idx
  obtain ⟨a,ga,az⟩ := send e r.rise (C:=(C.guard δ.base y).more T)
    (Fits.more.mpr ⟨Fits.guard.mpr ⟨gz _ (Finset.mem_insert_self ..),p⟩,b⟩)
  obtain ⟨l,ia⟩ := Fits.more.mp ga
  obtain ⟨gc,ya⟩ := Fits.guard.mp l
  have yq := r.low.floor (W.weaken ya (r.below 0))
  have f : Layer δ W k q ρ m t V.length y a {a} B o := by
    rcases g with h|⟨P,b,c,d,use,loc⟩
    · exact .tip h yq
    exact .knot use loc (W.weaken ya (r.below _)) yq
  refine ⟨_,_,s.push f ia,Finset.forall_mem_union.mpr ⟨b,by simpa using W.valid az⟩,az,?_⟩
  rw [←Finset.insert_union];exact Finset.forall_mem_union.mpr ⟨all,by simpa⟩

theorem Carry.insert (s : Carry δ W k q ρ C x z m t V) (ent : Entry m t a b V.length o) (v : ValidTail D) (ne : D ≠ []) (ji : mass D < i) :
    Carry δ W k q ρ C x z o (V.length+1) (V ++ body a b V.length D) := by
  obtain ⟨T,y,s,b,p,all⟩ := s
  let E := (C.guard δ.base y).more T
  have g : All W E (Insert.insert z J) := by
    intro w hw
    refine Fits.more.mpr ⟨Fits.guard.mpr ⟨gz _ hw,?_⟩,?_⟩
    · rcases Finset.mem_insert.mp hw with rfl|h
      · exact p
      exact W.trans p (W.weaken (idx.2 _ h) r.rise)
    rcases Finset.mem_insert.mp hw with rfl|h
    · exact b
    exact fun _ ht => (b _ ht).trans (W.valid (idx.2 _ h))
  obtain ⟨u,K,gu,uz,kz,iu⟩ := idx.reduce r.rise g ⟨mass D,ji⟩
  have s₀ := Fits.more.mp (gu _ (Finset.mem_insert_self ..))
  have yu := (Fits.guard.mp s₀.1).2
  have st := s.push (.bundle ent ⟨v,ne⟩ yu iu (W.weaken yu (r.below _))
    (r.low.floor (W.weaken yu (r.below 0))) r.top) s₀.2
  refine ⟨_,_,st,Finset.forall_mem_union.mpr ⟨b,(Finset.forall_mem_insert ..).mpr ⟨W.valid uz,kz⟩⟩,uz,?_⟩
  rw [←Finset.insert_union]
  exact Finset.forall_mem_union.mpr ⟨all,fun _ h => (Fits.guard.mp (Fits.more.mp (gu _ h)).1).1⟩

theorem Carry.start (s : Carry δ W k q ρ C x z m t V) (ent : Entry m t a b V.length o)
    (v : ValidTail D) (lt : mass D < i) :
    Carry δ W k q ρ C x z o (V.length+1) (V ++ body a b V.length D) := by
  by_cases ne : D = []
  · subst D
    cases ent with
    | global => exact s.more r idx gz (.inl (.first _))
    | localAt _ use => exact s.more r idx gz (.inr ⟨_,_,_,_,use,.one _⟩)
  exact s.insert r idx gz ent v ne lt

theorem Carry.duo (s : Carry δ W k q ρ C x z o (u+1) V) (ent : Entry m t a b u o)
    (len : V.length+1=pin u D) :
    ∃ E : Key, Carry δ W k q ρ C x z (E.add (pin u D) (pin u D+1) (pin u D+1)) (pin u D+1)
      (V ++ More.duo a b u (pin u D)) := by
  have h : u+1 < pin u D := pin_hi _ _
  cases ent with
  | global =>
    have s₁ := s.more r idx gz (.inl (.pair _ _ (by omega)))
    rw [len] at s₁
    have s₂ := s₁.more r idx gz (.inl (.triple _ _ _ h))
    simp only [List.length_append,List.length_singleton,len,List.append_assoc,List.singleton_append] at s₂
    exact ⟨_,s₂⟩
  | @localAt M P a b _ use =>
    have s₁ := s.more r idx gz (.inr ⟨P,a,_,u+1,Sub.refl _,.two _ _⟩)
    rw [len] at s₁
    have s₂ := s₁.more r idx gz (.inr ⟨P,a,_,u+1,Sub.refl _,.three _ _ h⟩)
    simp only [List.length_append,List.length_singleton,len,List.append_assoc,List.singleton_append] at s₂
    exact ⟨_,s₂⟩

theorem Carry.bare (s : Carry δ W k q ρ C x z m t V) (l : V.length=u) (ent : Entry m t a b u o) (v : ValidTail D) (lt : mass D < i) :
    ∃ E : Key, Carry δ W k q ρ C x z (E.add (pin u D) (pin u D+1) (pin u D+1)) (pin u D+1)
      (V ++ More.bare a b u D) := by
  subst u
  have h := s.start r idx gz ent v lt
  have len : (V ++ body a b V.length D).length + 1 = pin V.length D := by rw [List.length_append,body_len];rfl
  have g := h.duo r idx gz ent len
  rw [List.append_assoc] at g
  exact g

theorem Carry.runs (s : Carry δ W k q ρ C x z (m.add c (c+1) (c+1)) (c+1) V)
    (l : V.length=c+1) (v : ValidTail D) (lt : mass D < i) (N : ℕ) : ∃ o t, Carry δ W k q ρ C x z o t (V ++ stream D c N) := by
  induction N generalizing m V c with
  | zero => rw [stream,List.append_nil];exact ⟨_,_,s⟩
  | succ N ih =>
    obtain ⟨E,h⟩ := s.bare r idx gz l (.localAt _ (Sub.refl _)) v lt
    rw [stream,←List.append_assoc]
    exact ih h (by rw [List.length_append,bare_len];unfold pin;omega)

#print axioms Carry.insert
#print axioms Carry.bare
#print axioms Carry.runs
end
end OrdinalBridge.TbmsLower.Higher.Multi.More
