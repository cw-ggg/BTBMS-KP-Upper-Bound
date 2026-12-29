import R5NewAtomsRun

/-! 个体域取数、实数与区域内族的带标签不交和。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewAtoms
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation
open R5NewClock R5NewClock.Proof
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {D : Basis M} [OrderedBasis D] {W : Scope D} (A : Frame W) {t : Obj D}

def label (D : Basis M) [OrderedBasis D] (n : ℕ) := natObj D (num R n)

def tagged (n : ℕ) (x : Obj D) := pair (label R D n) x

def N (D : Basis M) [OrderedBasis D] (i : M.N) := tagged R 0 (natObj D i)
def X (x : A.view.R) := tagged R 1 x.val
def Y (f : A.view.F) := tagged R 2 f.val

theorem tag_inj (n : ℕ) : Function.Injective (tagged R (D:=D) n) :=
  fun _ _ e => (pair_injective e).2

theorem inj : Function.Injective (N R D) :=
  fun _ _ h => nat_inj D (tag_inj R 0 h)

theorem injX : Function.Injective (X R A) :=
  fun _ _ h => Subtype.ext (tag_inj R 1 h)

theorem injY : Function.Injective (Y R A) :=
  fun _ _ h => Subtype.ext (tag_inj R 2 h)

omit [LinearOrder M.N] [Zero M.N] in
theorem family_set (t : Obj D) : ∃ u, W.has t → W.has u ∧ ∀ a, mem a u ↔ mem a t ∧ Sub a A.set := by
  by_cases w : W.has t
  · obtain ⟨u,h,e⟩ := (Frame.sub_plain (Mark.id W) (Mark.const A.power.1)).fast.sep w
    exact ⟨u,fun _ => ⟨h,e⟩⟩
  exact ⟨t,fun h => (w h).elim⟩

def families (t : Obj D) := (family_set A t).choose

omit [LinearOrder M.N] [Zero M.N] in
theorem families_spec (w : W.has t) : W.has (families A t) ∧
    ∀ a, mem a (families A t) ↔ mem a t ∧ Sub a A.set := (family_set A t).choose_spec w

def cat (u v : Obj D) := Obj.union (dbl u v)

omit [LinearOrder M.N] [Zero M.N] in
theorem mem_cat (z u v : Obj D) : mem z (cat u v) ↔ mem z u ∨ mem z v := by
  rw [cat,mem_union]
  constructor
  · rintro ⟨a,h,k⟩
    rcases (mem_dbl _ _ _).mp h with rfl|rfl
    · exact .inl k
    exact .inr k
  exact fun h => h.elim (fun k => ⟨u,(mem_dbl _ _ _).mpr (.inl rfl),k⟩)
    (fun k => ⟨v,(mem_dbl _ _ _).mpr (.inr rfl),k⟩)

def block (n : ℕ) (a : Obj D) := product (dbl (label R D n) (label R D n)) a

theorem mem_block (n : ℕ) (z a : Obj D) : mem z (block R n a) ↔
    ∃ x, mem x a ∧ z = tagged R n x := by
  rw [block,mem_product]
  constructor
  · rintro ⟨i,j,h,k,rfl⟩
    obtain rfl := or_self_iff.mp ((mem_dbl _ _ _).mp h)
    exact ⟨j,k,rfl⟩
  exact fun ⟨x,h,e⟩ => ⟨_,x,(mem_dbl _ _ _).mpr (.inl rfl),h,e⟩

def base (t : Obj D) := cat (block R 0 (omegaObj D))
  (cat (block R 1 A.set) (block R 2 (families A t)))

include A in
theorem label_has (n : ℕ) : W.has (label R D n) :=
  Scope.down A.nums.omega (nat_mem D (num R n))

include A in
theorem block_has (n : ℕ) {x : Obj D} (h : W.has x) : W.has (block R n x) :=
  Scope.product (Scope.dbl (label_has R A n) (label_has R A n)) h

theorem has (w : W.has t) : W.has (base R A t) := by
  have d := @block_has _ _ _ R _ _ _ A
  exact Scope.union (Scope.dbl (d 0 A.nums.omega) (Scope.union (Scope.dbl
    (d 1 A.power.1) (d 2 (families_spec A w).1))))

theorem blockN (z : Obj D) : mem z (block R 0 (omegaObj D)) ↔ ∃ i, z = N R D i := by
  rw [mem_block]
  constructor
  · rintro ⟨x,h,rfl⟩
    obtain ⟨i,rfl⟩ := (numbers _).mp h
    exact ⟨i,rfl⟩
  exact fun ⟨i,h⟩ => ⟨_,nat_mem D i,h⟩

theorem blockX (z : Obj D) : mem z (block R 1 A.set) ↔ ∃ x, z = X R A x := by
  rw [mem_block]
  exact ⟨fun ⟨x,h,k⟩ => ⟨⟨x,h⟩,k⟩,fun ⟨x,h⟩ => ⟨_,x.property,h⟩⟩

theorem blockY (w : W.has t) (z : Obj D) : mem z (block R 2 (families A t)) ↔
    ∃ f, A.region t f ∧ z = Y R A f := by
  rw [mem_block]
  constructor
  · rintro ⟨x,h,k⟩
    obtain ⟨m,s⟩ := (families_spec A w).2 x |>.mp h
    exact ⟨⟨x,Scope.down w m,s⟩,m,k⟩
  exact fun ⟨f,h,k⟩ => ⟨_,((families_spec A w).2 _).mpr ⟨h,f.property.2⟩,k⟩

theorem mem_base (w : W.has t) (z : Obj D) : mem z (base R A t) ↔
    (∃ i, z = N R D i) ∨ (∃ x, z = X R A x) ∨ (∃ f, A.region t f ∧ z = Y R A f) := by
  rw [base,mem_cat,mem_cat,blockN,blockX,blockY R A w]

include A in
theorem tag_plain (n : ℕ) : LocalRelation W (fun x z => z = tagged R n x) :=
  fun _ _ _ _ p q => Plain.pair q (Mark.const (label_has R A n)) p

include A in
theorem localN : LocalRelation W (fun a b => ∃ i, a = natObj D i ∧ b = N R D i) := by
  intro T τ a b p q
  refine some_plain A (Q:=fun z i => a z = i ∧ b z = tagged R 0 i) ?_
  intro U υ π m i k
  exact (Plain.eq (m.pull p) k).and (tag_plain R A 0 k (m.pull q))

theorem localX : LocalRelation W (fun a b => ∃ x, a = x.val ∧ b = X R A x) := by
  intro T τ a b p q
  refine ((Plain.mem p (Mark.const A.power.1)).and (tag_plain R A 1 p q)).congr ?_
  intro z
  constructor
  · exact fun ⟨m,h⟩ => ⟨⟨_,m⟩,rfl,h⟩
  rintro ⟨x,h,k⟩
  rw [h]
  exact ⟨x.property,k⟩

theorem localY (w : W.has t) : LocalRelation W
    (fun a b => ∃ f, A.region t f ∧ a = f.val ∧ b = Y R A f) := by
  intro T τ a b p q
  refine ((Plain.mem p (Mark.const (families_spec A w).1)).and (tag_plain R A 2 p q)).congr ?_
  intro z
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨u,v⟩ := ((families_spec A w).2 _).mp m
    exact ⟨⟨_,Scope.down w u,v⟩,u,rfl,h⟩
  rintro ⟨f,h,k,l⟩
  rw [k]
  exact ⟨((families_spec A w).2 _).mpr ⟨h,f.property.2⟩,l⟩

end R5NewAtoms
