import OrdinalBridge.Cap.Reset

/-! Realize a full marked packet after a reachable prefix using two fresh witnesses. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Next
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I S T : Finset X}
  {k q j n t : ℕ} {C : Env X} {V B : Diagram} {ρ : ℕ → ℕ} {m o : Key}

structure Setup (W : Static L ((· < ·) : X → X → Prop)) (k q : ℕ) (ρ : ℕ → ℕ) (j n : ℕ) : Prop where
  pay : Pays W k epsilon
  lo : L k q
  scale : Scale L q ρ
  mid : ∀ i, L (ρ i) j
  hi : L j n

variable {E : Setup W k q ρ j n}

def Carry (W : Static L ((· < ·) : X → X → Prop)) (k q : ℕ) (ρ : ℕ → ℕ) (j : ℕ)
    (C : Env X) (x z : X) (m : Key) (t : ℕ) (V : Diagram) :=
  ∃ T y, Site W k q ρ x m t y T V ∧ Below T z ∧ W.edge j y z ∧ All W C (insert x T)

theorem Carry.more (s : Carry W k q ρ j C x z m t V) (r : Scale L q ρ) (u : ∀ i, L (ρ i) j)
    (w : L j n) (e : W.edge n z v) (gz : Fits W C z)
    (g : Global m t V.length o B ∨ ∃ P a b d, Use m P a b d ∧ Local P a b d t V.length o B) :
    Carry W k q ρ j C x z o (V.length+1) (V ++ B) := by
  obtain ⟨T,y,s,b,p,all⟩ := s
  obtain ⟨a,ga,az⟩ := send e w (C:=(C.guard j y).more T)
    (Fits.more.mpr ⟨Fits.guard.mpr ⟨gz,p⟩,b⟩)
  obtain ⟨l,ia⟩ := Fits.more.mp ga
  obtain ⟨gc,ya⟩ := Fits.guard.mp l
  have yq := r.floor (W.weaken ya (u 0))
  have f : Tree W k q ρ m t V.length y a {a} B o := by
    rcases g with h|⟨P,b,c,d,use,loc⟩
    · exact .tip h yq
    exact .knot use loc (W.weaken ya (u _)) yq
  refine ⟨_,_,s.push f ia,Finset.forall_mem_union.mpr ⟨b,by simpa using W.valid az⟩,az,?_⟩
  rw [←Finset.insert_union];exact Finset.forall_mem_union.mpr ⟨all,by simpa⟩

variable {c : ℕ}
theorem Carry.rungs (s : Carry W k q ρ j C x z (m.add c (c+1) (c+1)) (c+1) V) (len : V.length = c+1)
    (r : Scale L q ρ) (u : ∀ i, L (ρ i) j) (w : L j n) (e : W.edge n z v) (gz : Fits W C z) (N : ℕ) :
    ∃ o t, Carry W k q ρ j C x z o t (V ++ ladder c N) := by
  induction N generalizing V m c with
  | zero => simp only [ladder,List.append_nil];exact ⟨_,_,s⟩
  | succ N ih =>
    have s₁ := s.more r u w e gz (.inr ⟨m,c,c+1,c+1,Sub.refl _,.one _⟩)
    rw [len] at s₁
    have s₂ := s₁.more r u w e gz (.inr ⟨m,c,c+1,c+2,Sub.refl _,.two _ _⟩)
    rw [List.length_append,len,List.length_singleton] at s₂
    have s₃ := s₂.more r u w e gz (.inr ⟨m,c,c+1,c+2,Sub.refl _,.three _ _ (by omega)⟩)
    simp only [List.length_append,len,List.length_singleton,List.append_assoc] at s₃
    rw [ladder,←List.append_assoc]
    exact ih (c:=c+3) (m:=m.add c (c+1) (c+2)) s₃ (by rw [List.length_append,len];rfl)

theorem Carry.close (s : Carry W k q ρ j C x z m t V) (r : Setup W k q ρ j n)
    (p : Path IBLP.D V) (gz : Fits W C z) (e : W.edge n z v) :
    ∃ T, All W C T ∧ Below T v ∧ Strong W T (R V) := by
  obtain ⟨T,y,s,b,h,g⟩ := s
  have yq := r.scale.floor (W.weaken h (r.mid 0))
  have xe := W.valid (s.high yq)
  have st : Strong W (insert x (T ∪ {z})) (R V) := by
    cases s with
    | base _ c _ => exact c.mono (Finset.insert_subset_insert _ Finset.subset_union_left)
    | @push m o t y₀ y₁ S U V B h w i =>
      have a : Forest.After W k y U {z} [] := by
        refine ⟨Path.ofPrefix List.nil_prefix,⟨?_,by simpa using W.weaken yq r.lo⟩,?_⟩
        · rw [rank_empty,zero_add];exact .one
        simp only [Finset.mem_singleton,forall_eq];exact fun _ ht => b _ (Finset.mem_union_right _ ht)
      rw [Finset.union_assoc]
      simpa only [Forest.attach,List.map_nil,List.append_nil] using
        tree_cost r.pay r.lo r.scale h w i a (by simpa [Forest.attach] using p)
  rw [←Finset.insert_union] at st
  exact ⟨_,Finset.forall_mem_union.mpr ⟨g,by simpa⟩,
    Finset.forall_mem_union.mpr ⟨(Finset.forall_mem_insert ..).mpr
      ⟨xe.trans (W.valid e),fun _ ht => (b _ ht).trans (W.valid e)⟩,by simpa using W.valid e⟩,st⟩

theorem Carry.packet (s : Carry W k q ρ j C x z blank 0 V) (r : Setup W k q ρ j n)
    (e : W.edge n z v) (gz : Fits W C z) (N : ℕ) :
    ∃ o t, Carry W k q ρ j C x z o t (V ++ cap V.length ++ ladder (V.length+2) N) := by
  have a := s.more r.scale r.mid r.hi e gz (.inl (.first _))
  have b := a.more r.scale r.mid r.hi e gz (.inl (.pair _ _ (by omega)))
  simp only [List.length_append,List.length_singleton] at b
  have c := b.more r.scale r.mid r.hi e gz (.inl (.triple _ _ _ (by simp only;omega)))
  simp only [List.length_append,List.length_singleton,List.append_assoc] at c
  have base : Carry W k q ρ j C x z ((Key.mk (V.length+1) []).add (V.length+2) (V.length+3) (V.length+3))
      (V.length+3) (V ++ cap V.length) := by simp only [List.singleton_append] at c;exact c
  exact base.rungs (by rw [List.length_append];rfl) r.scale r.mid r.hi e gz N

theorem lock_strong (r : Setup W k q ρ j n) (s : Site W k q ρ x blank 0 x S V)
    (b : Below S z) (h : W.edge j x z) (e : W.edge n z v) (p : Path IBLP.D (locked V)) :
    Strong W (insert x (S ∪ {z,v})) (R (locked V)) := by
  obtain ⟨K,ks⟩ := s.support
  have mx := Finset.mem_insert_self x (S ∪ {z,v})
  have sub : insert x S ⊆ insert x (S ∪ {z,v}) := Finset.insert_subset_insert _ Finset.subset_union_left
  have mz : z ∈ insert x (S ∪ {z,v}) := by simp
  have mv : v ∈ insert x (S ∪ {z,v}) := by simp
  rw [Strong]
  refine ⟨insert j (insert n K),fun f c C g a ha => ?_⟩
  have site := ks f (c.restrict ((Finset.subset_insert ..).trans (Finset.subset_insert ..)) sub)
  have hf := c.keep j (by simp) _ mx _ mz h
  have ef := c.keep n (by simp) _ mz _ mv e
  have bf : Below (S.image f) (f z) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    exact c.inc _ (sub (Finset.mem_insert_of_mem hi)) _ mz (b _ hi)
  have gf : All W C ((insert x S).image f) := fun _ ht => g _ (Finset.image_mono f sub ht)
  rw [Finset.image_insert] at gf
  have carry : Carry W k q ρ j C (f x) (f z) blank 0 V := ⟨_,_,site,bf,hf,gf⟩
  have gz := g _ (Finset.mem_image_of_mem f mz)
  have sp := sound030.ofPath p
  rw [expand_lim sp (by rw [lock_eq,lastLine];exact Nat.zero_lt_succ _),Ordinal.lt_iSup_iff] at ha
  obtain ⟨N,hn⟩ := ha
  have pn := p.next (N+2) (sp.always _)
  rw [lock_step s.bounds.1] at hn pn
  obtain ⟨o,t,l⟩ := carry.packet r ef gz (N+1)
  obtain ⟨T,gT,bT,cost⟩ := l.close r pn gz ef
  have fv := Finset.mem_image_of_mem f mv
  exact ⟨_,⟨_,fv,le_rfl⟩,g _ fv,T,gT,bT,cost.down hn.le⟩

#print axioms Carry.packet
#print axioms lock_strong
end
end OrdinalBridge.TbmsLower.Higher.Multi.Next
