import OrdinalBridge.Cap.Budget

/-! Use the rank induction hypothesis only on genuine children of the terminal control. -/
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

theorem bundle_bound (r : ScalePair L q ρ δ) (l : L k q) (ih : Prior δ W k q ρ β)
    (s : Seat δ W k q ρ x m t y S V) (ent : Entry m t a b V.length o)
    (below : Below S z) (h : W.edge (δ i) y z) (e : W.edge (δ (i+1)) z v)
    (p : Path IBLP.D (V ++ full a b V.length i)) (hb : R (V ++ full a b V.length i) = β) :
    Strong W (insert x (S ∪ {z,v})) β := by
  have range : a < b ∧ b ≤ V.length := by
    cases ent with
    | global => exact ⟨Nat.zero_lt_one,s.bounds.1⟩
    | localAt _ use => exact ⟨(s.bounds.2.2.use use).2.2.1,s.bounds.2.1⟩
  obtain ⟨K,ks⟩ := s.support
  have sub : insert x S ⊆ insert x (S ∪ {z,v}) := Finset.insert_subset_insert _ Finset.subset_union_left
  have mz : z ∈ insert x (S ∪ {z,v}) := by simp
  have mv : v ∈ insert x (S ∪ {z,v}) := by simp
  rw [Strong]
  refine ⟨insert (δ i) (insert (δ (i+1)) K),fun f c C g price ha => ?_⟩
  have site := ks f (c.restrict ((Finset.subset_insert ..).trans (Finset.subset_insert ..)) sub)
  have hf := c.keep (δ i) (by simp) _ (sub s.mem) _ mz h
  have ef := c.keep (δ (i+1)) (by simp) _ mz _ mv e
  have bf : Below (S.image f) (f z) := by
    intro w hw
    obtain ⟨w,hw₀,rfl⟩ := Finset.mem_image.mp hw
    exact c.inc _ (sub (Finset.mem_insert_of_mem hw₀)) _ mz (below _ hw₀)
  have gf : All W C ((insert x S).image f) := fun _ ht => g _ (Finset.image_mono f sub ht)
  rw [Finset.image_insert] at gf
  have carry : Carry δ W k q ρ i C (f x) (f z) m t V := ⟨_,_,site,bf,hf,gf⟩
  have gz := g _ (Finset.mem_image_of_mem f mz)
  have sp := sound030.ofPath p
  rw [←hb,expand_lim sp (by rw [full,←List.append_assoc,lastLine];exact Nat.zero_lt_succ _),Ordinal.lt_iSup_iff] at ha
  obtain ⟨N,hn⟩ := ha
  have pn := p.next (N+2) (sp.always _)
  have lt := (step_lt sp (Y:=op _ (N+2)) ⟨by simp [full],_,rfl⟩).trans_eq hb
  rw [bundle_op rfl range.1 range.2] at hn pn lt
  obtain ⟨_,d⟩ := carry.bare r ef gz rfl ent
  obtain ⟨_,_,T,w,seat,bw,ew,gw⟩ := d.runs r ef gz (by rw [List.length_append,bare_len];unfold pin;omega) (N+1)
  have wq := r.low.floor (W.weaken ew (r.below 0 _))
  have cost := seat.close ih (W.weaken wq l) bw pn lt
  rw [←Finset.insert_union] at cost
  have ev := W.valid ef
  have fv := Finset.mem_image_of_mem f mv
  exact ⟨_,⟨_,fv,le_rfl⟩,g _ fv,_,Finset.forall_mem_union.mpr ⟨gw,by simpa⟩,
    Finset.forall_mem_union.mpr ⟨(Finset.forall_mem_insert ..).mpr
      ⟨(W.valid (seat.high wq)).trans ev,fun _ ht => (bw _ ht).trans ev⟩,by simpa using ev⟩,cost.down hn.le⟩

#print axioms bundle_bound
end
end OrdinalBridge.TbmsLower.Higher.Multi.Reach
