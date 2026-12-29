import OrdinalBridge.Cap.CapCost

/-! Place an internal starred root below a common endpoint. Based on Ladder. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Next
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open Forest (attach After join_eq tail_step)
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j t u a b h : ℕ} {C : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ}
open Nested
variable {m P o F H : Key} {d c e i : ℕ}
open Marked


def box : Root where
  body := resetRows
  nz := by intro u; simp [resetRows]
  move := by
    intro u n f l
    have h (i : ℕ) (p : 0 < i) : f (u+i) = u+n+i := by rw [l.high _ (by omega)];omega
    simp only [resetRows,cap,closing,List.map_append,List.map_cons,List.map_nil,pushLine,l.zero,l.one,
      h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide)]

theorem box_fund {n : ℕ} (s : Setup W k q ρ j n) : Fund box W k n := by
  intro x z v S V l st low xz zv b p
  exact lock_strong s (.base l st low) b (W.weaken xz s.hi) zv p

def Frame (W : Static L ((· < ·) : X → X → Prop)) (k q : ℕ) (ρ : ℕ → ℕ) (j : ℕ)
    (m : Key) (t : ℕ) (V : Diagram) :=
  ∃ x T y, Seat box W k q ρ x m t y T V ∧ Below T W.p ∧ W.edge j y W.p

variable {n : ℕ}

theorem Frame.more (s : Frame W k q ρ j m t V) (r : Scale L q ρ) (u : ∀ i, L (ρ i) j) (w : L j n)
    (g : Global m t V.length o B ∨ ∃ P a b d, Use m P a b d ∧ Local P a b d t V.length o B) :
    Frame W k q ρ j o (V.length+1) (V ++ B) := by
  obtain ⟨x,T,y,s,b,e⟩ := s
  let C : Env X := ⟨∅,∅,by simp⟩
  obtain ⟨z,gz,zp⟩ := send (W.initial n) w (C:=(C.guard j y).more T)
    (Fits.more.mpr ⟨Fits.guard.mpr ⟨by simp [Fits,C],e⟩,b⟩)
  obtain ⟨l,iz⟩ := Fits.more.mp gz
  have yz := (Fits.guard.mp l).2
  have yq := r.floor (W.weaken yz (u 0))
  have f : Layer box W k q ρ m t V.length y z {z} B o := by
    rcases g with a|⟨P,a,b,d,use,loc⟩
    · exact .tip a yq
    exact .knot use loc (W.weaken yz (u _)) yq
  exact ⟨_,_,_,s.push f iz,Finset.forall_mem_union.mpr ⟨b,by simpa using W.valid zp⟩,zp⟩

theorem Frame.rungs (s : Frame W k q ρ j (m.add c (c+1) (c+1)) (c+1) V) (len : V.length = c+1)
    (r : Scale L q ρ) (u : ∀ i, L (ρ i) j) (w : L j n) (N : ℕ) :
    ∃ o t, Frame W k q ρ j o t (V ++ ladder c N) := by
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

theorem ready [IsWellOrder ℕ L] (l : L k q) (r : Scale L q ρ) (u : ∀ i, L (ρ i) j) (w : L j n)
    (ha : R four ≤ typein L j) (W : Static L ((· < ·) : X → X → Prop)) :
    Frame W k q ρ j ⟨5,[]⟩ 5 Q := by
  let C : Env X := ⟨∅,∅,by simp⟩
  obtain ⟨x,_,xp⟩ := send (W.initial n) w (C:=C) (by simp [Fits,C])
  obtain ⟨y,z,gy,gz,yz,zp⟩ := pair (W.initial n) w (C:=C.guard j x)
    (Fits.guard.mpr ⟨by simp [Fits,C],xp⟩)
  have kj := _root_.trans l (show L q j by rw [←r.base];exact u _)
  have xy := W.weaken (Fits.guard.mp gy).2 kj
  have xz := W.weaken (Fits.guard.mp gz).2 kj
  have s : Frame W k q ρ j blank 0 four :=
    ⟨x,{y,z},x,.base (by decide) ((height yz ha).mono (Finset.subset_insert ..)) (by simp [xy,xz]),
      by simp [Below,W.valid zp,W.valid (W.trans yz zp)],xp⟩
  obtain ⟨x,T,y,s,b,e⟩ := s
  obtain ⟨z,v,gz,_,zv,vp⟩ := Higher.pair (W.initial n) w (C:=(C.guard j y).more T)
    (Fits.more.mpr ⟨Fits.guard.mpr ⟨by simp [Fits,C],e⟩,b⟩)
  have yz := (Fits.guard.mp (Fits.more.mp gz).1).2
  have b' := (Fits.more.mp gz).2
  rw [Q_packet]
  exact ⟨_,_,_,s.push (.init (r.floor (W.weaken yz (u 0))) (r.floor (W.weaken zv (u 0)))) b',
    Finset.forall_mem_union.mpr ⟨b,by simp [W.valid (W.trans zv vp),W.valid vp]⟩,W.trans zv vp⟩

theorem Frame.bound [WellFoundedLT X] (s : Frame W k q ρ j m t V) (p : Path IBLP.D V)
    (fund : Fund box W k q) (pay : Pays W k epsilon) (l : L k q) (r : Scale L q ρ) (u : ∀ i, L (ρ i) j) :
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
      simpa only [attach,List.map_nil,List.append_nil] using tree_cost fund pay l r h w i a (by simpa [attach] using p)
  let C : Env X := ⟨∅,∅,by simp⟩
  apply st.bound (C:=C) (by simp [All,Fits,C])
  intro v hv
  apply (typein_lt_typein _).mpr
  rcases Finset.mem_insert.mp hv with rfl|h
  · exact xe.trans W.lt
  rcases Finset.mem_union.mp h with h|h
  · exact (b _ h).trans W.lt
  rw [Finset.mem_singleton.mp h];exact W.lt

#print axioms box_fund
#print axioms ready
#print axioms Frame.bound
end
end OrdinalBridge.TbmsLower.Higher.Multi.Next
