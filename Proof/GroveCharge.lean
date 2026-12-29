import GroveStep
/- Adapted from capfinal/FruitCharge.lean for the joint system with Further.slab. -/

/-! Use the rank induction hypothesis only on genuine children of the terminal control. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Grove
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open More (Trail ValidTail body body_len span_pos Bands Entry ScalePair index_point)
open scoped Ordinal
noncomputable section
variable {δ : Bands}
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j t u a b h : ℕ} {C : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ}
variable {m P o F H : Key} {d c : ℕ}
variable {β : Ordinal.{0}} {D : Trail}

theorem bundle_bound (r : ScalePair L q ρ δ) (l : L k q) (ih : Prior δ W k q ρ β)
    (s : Seat δ W k q ρ x m t y S V) (ent : Entry m t a b V.length o)
    (val : ValidTail D ∧ D ≠ [])
    (below : Below S z) (h : W.edge δ.base y z) (idx : Index W δ.high z J (More.mass D))
    (p : Path IBLP.D (V ++ body a b V.length D)) (hb : R (V ++ body a b V.length D) = β) :
    Strong W (insert x (S ∪ insert z J)) β := by
  have range : a < b ∧ b ≤ V.length := by
    cases ent with
    | global => exact ⟨Nat.zero_lt_one,s.bounds.1⟩
    | localAt _ use => exact ⟨(s.bounds.2.2.use use).2.2.1,s.bounds.2.1⟩
  obtain ⟨K,ks⟩ := s.support
  have sub : insert x S ⊆ insert x (S ∪ insert z J) := Finset.insert_subset_insert _ Finset.subset_union_left
  have mz : z ∈ insert x (S ∪ insert z J) := by simp
  have ji : insert z J ⊆ insert x (S ∪ insert z J) := Finset.subset_union_right.trans (Finset.subset_insert ..)
  obtain ⟨A,ia⟩ := idx.support
  rw [Strong]
  refine ⟨insert δ.base (A ∪ K),fun f c C g price ha => ?_⟩
  have site := ks f (c.restrict (Finset.subset_union_right.trans (Finset.subset_insert ..)) sub)
  have hf := c.keep δ.base (by simp) _ (sub s.mem) _ mz h
  have ef := ia f (c.restrict (Finset.subset_union_left.trans (Finset.subset_insert ..)) ji)
  have bf : Below (S.image f) (f z) := by
    intro w hw
    obtain ⟨w,hw₀,rfl⟩ := Finset.mem_image.mp hw
    exact c.inc _ (sub (Finset.mem_insert_of_mem hw₀)) _ mz (below _ hw₀)
  have gf : All W C ((insert x S).image f) := fun _ ht => g _ (Finset.image_mono f sub ht)
  rw [Finset.image_insert] at gf
  have carry : Carry δ W k q ρ C (f x) (f z) m t V := ⟨_,_,site,bf,hf,gf⟩
  have gz : All W C ((insert z J).image f) := fun _ ht => g _ (Finset.image_mono f ji ht)
  rw [Finset.image_insert] at gz
  have sp := sound030.ofPath p
  rw [←hb,expand_lim sp (More.active_pos rfl range.1 range.2 val.1 val.2 p),Ordinal.lt_iSup_iff] at ha
  obtain ⟨N,hn⟩ := ha
  have pn := p.next (N+2) (sp.always _)
  have lt := (step_lt sp (Y:=op _ (N+2)) ⟨by exact List.ne_nil_of_length_pos (by rw [List.length_append,body_len];have := span_pos D;omega),_,rfl⟩).trans_eq hb
  obtain ⟨_,_,T,w,seat,bw,ew,gw⟩ := carry.child r ef gz ent range.1 range.2 val p N
  have wq := r.low.floor (W.weaken ew (r.below 0))
  have cost := seat.close ih (W.weaken wq l) bw pn lt
  rw [←Finset.insert_union] at cost
  obtain ⟨v,hv,ev'⟩ := index_point ef
  have ev := W.valid ev'
  have fv := Finset.image_mono f ji (show v ∈ (insert z J).image f by rw [Finset.image_insert];exact Finset.mem_insert_of_mem hv)
  exact ⟨_,⟨_,fv,le_rfl⟩,g _ fv,_,Finset.forall_mem_union.mpr ⟨gw,by simpa using gz _ (Finset.mem_insert_self ..)⟩,
    Finset.forall_mem_union.mpr ⟨(Finset.forall_mem_insert ..).mpr
      ⟨(W.valid (seat.high wq)).trans ev,fun _ ht => (bw _ ht).trans ev⟩,by simpa using ev⟩,cost.down hn.le⟩

#print axioms bundle_bound
end
end OrdinalBridge.TbmsLower.Higher.Multi.Grove
