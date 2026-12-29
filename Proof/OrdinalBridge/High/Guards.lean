import OrdinalBridge.Beyond

/-! Finite diagrams admitting arbitrary simultaneous guard requirements. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher
open Ordinal TBMS.PTO
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  (W : Static L ((· < ·) : X → X → Prop))

structure Env (X : Type) where
  pts : Finset X
  guards : Finset (ℕ × X)
  sub : ∀ p ∈ guards, p.2 ∈ pts

def Fits (C : Env X) (x : X) :=
  (∀ y ∈ C.pts, y < x) ∧ (∀ p ∈ C.guards, W.edge p.1 p.2 x)

def All (C : Env X) (S : Finset X) := ∀ x ∈ S, Fits W C x

def Env.more (C : Env X) (S : Finset X) : Env X :=
  ⟨C.pts ∪ S,C.guards,fun _ hp => Finset.mem_union_left _ (C.sub _ hp)⟩

def Env.guard (C : Env X) (k : ℕ) (x : X) : Env X :=
  ⟨insert x C.pts,insert (k,x) C.guards,by
    simp only [Finset.forall_mem_insert];exact ⟨Finset.mem_insert_self ..,
      fun p hp => Finset.mem_insert_of_mem (C.sub _ hp)⟩⟩


/-- Strength is uniform in every copy of a finite diagram. The bound on `z`
uses a point of the copy, so a greatest ambient element causes no exception. -/
def Strong (S : Finset X) (a : Ordinal.{0}) : Prop :=
  ∃ J : Finset ℕ, ∀ (f : X → X), Copy W J S f → ∀ C : Env X,
    All W C (S.image f) → ∀ b < a,
    ∃ z : X, (∃ y ∈ S.image f, z ≤ y) ∧ Fits W C z ∧
      ∃ T : Finset X, All W C T ∧ Below T z ∧ Strong T b
termination_by a

variable {W} {J K : Finset ℕ} {C : Env X} {x y z : X} {f : X → X}
  {S T : Finset X} {a b : Ordinal.{0}}

variable {k : ℕ}
theorem Fits.more : Fits W (C.more S) x ↔ Fits W C x ∧ Below S x := by
  simp only [Fits, Env.more, Finset.forall_mem_union, Below]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

theorem Fits.guard : Fits W (C.guard k y) x ↔ Fits W C x ∧ W.edge k y x := by
  simp only [Fits, Env.guard, Finset.forall_mem_insert]
  exact ⟨fun h => ⟨⟨h.1.2,h.2.2⟩,h.2.1⟩,fun h => ⟨⟨W.valid h.2,h.1.1⟩,h.2,h.1.2⟩⟩

theorem Strong.zero : Strong W S 0 := by
  rw [Strong]
  exact ⟨∅,fun _ _ _ _ _ h => (not_lt_of_ge bot_le h).elim⟩

theorem Strong.down (h : Strong W S a) (l : b ≤ a) : Strong W S b := by
  rw [Strong] at h ⊢
  obtain ⟨J,s⟩ := h
  exact ⟨J,fun f c C t d hd => s f c C t d (hd.trans_le l)⟩

theorem Strong.support (h : Strong W S a) :
    ∃ J, ∀ f, Copy W J S f → Strong W (S.image f) a := by
  rw [Strong] at h
  obtain ⟨J,s⟩ := h
  refine ⟨J,fun f c => ?_⟩
  rw [Strong]
  refine ⟨J,fun g d => ?_⟩
  rw [Finset.image_image]
  have m := fun (x : X) (hx : x ∈ S) => Finset.mem_image_of_mem f hx
  exact s (g ∘ f) ⟨fun x hx y hy l => d.inc _ (m x hx) _ (m y hy) (c.inc _ hx _ hy l),
    fun i hi x hx y hy e => d.keep i hi _ (m x hx) _ (m y hy) (c.keep i hi _ hx _ hy e)⟩

theorem Strong.one : Strong W {x} 1 := by
  rw [Strong]
  refine ⟨∅,fun f _ C t b hb => ?_⟩
  have m : f x ∈ ({x} : Finset X).image f := by simp
  rw [Order.lt_one_iff] at hb
  subst b
  exact ⟨f x,⟨_,m,le_rfl⟩,t _ m,∅,by simp [All],by simp [Below],.zero⟩

/-- Independent consecutive diagrams add their strengths in order. -/
theorem Strong.add (s : Strong W S a) (t : Strong W T b)
    (st : ∀ y ∈ T, Below S y) : Strong W (S ∪ T) (a + b) := by
  induction b using WellFoundedLT.induction generalizing S T with
  | ind b ih =>
    obtain ⟨K,ks⟩ := s.support
    rw [Strong] at s t ⊢
    obtain ⟨J,js⟩ := s
    obtain ⟨D,ds⟩ := t
    refine ⟨(J ∪ K) ∪ D,fun f c C u d hd => ?_⟩
    rw [Finset.image_union] at u ⊢
    simp only [All,Finset.forall_mem_union] at u
    by_cases l : d < a
    · obtain ⟨z,⟨y,hy,zy⟩,v⟩ := js f (c.restrict
        (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_left) C u.1 d l
      exact ⟨z,⟨y,Finset.mem_union_left _ hy,zy⟩,v⟩
    have eq := Ordinal.add_sub_cancel_of_le (le_of_not_gt l)
    have db := (add_lt_add_iff_left a).mp (eq.trans_lt hd)
    have good : All W (C.more (S.image f)) (T.image f) := by
      intro y hy
      refine Fits.more.mpr ⟨u.2 y hy,?_⟩
      intro x hx
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
      exact c.inc r (Finset.mem_union_left _ hr) q (Finset.mem_union_right _ hq) (st q hq r hr)
    obtain ⟨z,⟨y,hy,zy⟩,v,U,gu,bu,su⟩ := ds f
      (c.restrict Finset.subset_union_right Finset.subset_union_right) _ good _ db
    obtain ⟨gz,bz⟩ := Fits.more.mp v
    refine ⟨z,⟨y,Finset.mem_union_right _ hy,zy⟩,gz,S.image f ∪ U,?_,?_,?_⟩
    · exact Finset.forall_mem_union.mpr ⟨u.1,fun x hx => (Fits.more.mp (gu x hx)).1⟩
    · exact Finset.forall_mem_union.mpr ⟨bz,bu⟩
    · rw [← eq]
      exact ih _ db (ks f (c.restrict (Finset.subset_union_right.trans Finset.subset_union_left)
        Finset.subset_union_left)) su (fun x hx => (Fits.more.mp (gu x hx)).2)

variable {j q : ℕ}

/-- Apply `Static.reflect` to the sorted union of the prefix and the diagram. -/
theorem reflect_fixed (e : W.edge q x z) (m : x ∈ S) (g : All W C S)
    (b : Below S z) (J : Finset ℕ) :
    ∃ f, Copy W J S f ∧ All W C (S.image f) ∧ Below (S.image f) x ∧
      (∀ j ∈ J, L j q → W.edge j (f x) x) ∧ (∀ t ∈ S, t < x → f t = t) := by
  let D := C.pts ∪ S
  let E := D.orderIsoOfFin rfl
  let c : D := ⟨x,Finset.mem_union_right _ m⟩
  let F (i : Fin D.card) := (E i).val
  have rd (t : D) : F (E.symm t) = t.val := congrArg Subtype.val (E.apply_symm_apply t)
  have bd (t : D) : t.val < z := by
    rcases Finset.mem_union.mp t.property with h|h
    · exact ((g _ m).1 _ h).trans (W.valid e)
    · exact b _ h
  obtain ⟨G,inc,small,fix,keep,top⟩ := W.reflect F (E.symm c) (θ:=q) (u:=z) (J ∪ C.guards.image Prod.fst)
    (fun _ _ l => E.strictMono l) (fun i => bd (E i)) (by rw [rd]; exact e)
  rw [rd] at small top
  let f (t : X) := if h : t ∈ D then G (E.symm ⟨t,h⟩) else t
  have val (t : X) (h : t ∈ D) : f t = G (E.symm ⟨t,h⟩) := dif_pos h
  have copy : Copy W (J ∪ C.guards.image Prod.fst) D f := by
    constructor
    · intro t ht u hu l
      rw [val t ht,val u hu]
      exact inc _ _ (E.symm.strictMono (show (⟨t,ht⟩ : D) < ⟨u,hu⟩ from l))
    · intro i hi t ht u hu p
      rw [val t ht,val u hu]
      exact keep i hi _ _ (by rw [rd,rd]; exact p)
  have left : C.pts ⊆ D := Finset.subset_union_left
  have right : S ⊆ D := Finset.subset_union_right
  have fixed (t : X) (h : t ∈ C.pts) : f t = t := by
    rw [val t (left h)]
    exact (fix _ (E.symm.strictMono (show (⟨t,left h⟩ : D) < c from (g _ m).1 t h))).trans (rd _)
  refine ⟨f,copy.restrict Finset.subset_union_left right,?_,?_,?_,?_⟩
  · intro u hu
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
    constructor
    · intro w hw
      exact (fixed w hw).symm.trans_lt (copy.inc _ (left hw) _ (right ht) ((g _ ht).1 _ hw))
    · intro w hw
      have p := copy.keep w.1 (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.fst hw)) _ (left (C.sub _ hw)) _ (right ht)
        ((g _ ht).2 _ hw)
      rwa [fixed w.2 (C.sub _ hw)] at p
  · intro u hu
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
    rw [val t (right ht)]
    exact small _
  · intro i hi l
    rw [val x (right m)]
    exact top i (Finset.mem_union_left _ hi) l _ (by rw [rd]; exact W.weaken e l)

  · intro t ht l
    rw [val t (right ht)]
    exact (fix _ (E.symm.strictMono (show (⟨t,right ht⟩ : D) < c from l))).trans (rd _)

theorem reflect (e : W.edge q x z) (m : x ∈ S) (g : All W C S)
    (b : Below S z) (J : Finset ℕ) :
    ∃ f, Copy W J S f ∧ All W C (S.image f) ∧ Below (S.image f) x ∧
      ∀ j ∈ J, L j q → W.edge j (f x) x := by
  obtain ⟨f,c,a,r,t,_⟩ := reflect_fixed e m g b J
  exact ⟨f,c,a,r,t⟩

/-- Repeat a reflected diagram after the preceding copies, still below the cut. -/
theorem Strong.many (s : Strong W S a) (e : W.edge q x z) (m : x ∈ S)
    (g : All W C S) (b : Below S z) (lo : ∀ t ∈ S, x ≤ t) (n : ℕ) :
    ∃ T, All W C T ∧ Below T x ∧ Strong W T (a * n) := by
  obtain ⟨J,d⟩ := s.support
  induction n with
  | zero => rw [Nat.cast_zero,mul_zero]; exact ⟨∅,by simp [All],by simp [Below],.zero⟩
  | succ n ih =>
    obtain ⟨T,v,l,u⟩ := ih
    have g' : All W (C.more T) S := fun t ht =>
      Fits.more.mpr ⟨g _ ht,fun y hy => (l y hy).trans_le (lo t ht)⟩
    obtain ⟨f,c,p,r,_⟩ := reflect e m g' b J
    rw [Nat.cast_succ,mul_add_one]
    exact ⟨T ∪ S.image f,Finset.forall_mem_union.mpr ⟨v,fun y hy => (Fits.more.mp (p y hy)).1⟩,
      Finset.forall_mem_union.mpr ⟨l,r⟩,u.add (d f c) (fun y hy => (Fits.more.mp (p y hy)).2)⟩

theorem Strong.mono (s : Strong W S a) (st : S ⊆ T) : Strong W T a := by
  rw [Strong] at s ⊢
  obtain ⟨J,d⟩ := s
  refine ⟨J,fun f c C g b hb => ?_⟩
  have sub : S.image f ⊆ T.image f := Finset.image_mono f st
  obtain ⟨z,⟨y,hy,zy⟩,v⟩ := d f (c.restrict le_rfl st) C (fun y hy => g _ (sub hy)) b hb
  exact ⟨z,⟨y,sub hy,zy⟩,v⟩

/-- A new guard pointing to the diagram raises its strength from `a` to `ω ^ a`. -/
theorem Strong.power (s : Strong W S a) (e : ∀ y ∈ S, W.edge k x y) :
    Strong W (insert x S) (ω ^ a) := by
  induction a using WellFoundedLT.induction generalizing S x with
  | ind a ih =>
    by_cases ha : a = 0
    · rw [ha,opow_zero]
      exact (Strong.one (x:=x)).mono (by simp)
    rw [Strong] at s ⊢
    obtain ⟨J,d⟩ := s
    refine ⟨insert k J,fun f c C g b hb => ?_⟩
    obtain ⟨r,hr,n,hn⟩ := (lt_omega0_opow ha).mp hb
    rw [Finset.image_insert] at g ⊢
    simp only [All,Finset.forall_mem_insert] at g
    have good : All W (C.guard k (f x)) (S.image f) := by
      intro y hy
      refine Fits.guard.mpr ⟨g.2 y hy,?_⟩
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
      exact c.keep k (Finset.mem_insert_self ..) _ (Finset.mem_insert_self ..) _
        (Finset.mem_insert_of_mem ht) (e t ht)
    obtain ⟨z,⟨y,hy,zy⟩,v,U,u,l,h⟩ := d f (c.restrict (Finset.subset_insert ..)
      (Finset.subset_insert ..)) _ good r hr
    obtain ⟨gz,xz⟩ := Fits.guard.mp v
    have H := ih r hr h (x:=f x) (fun t ht => (Fits.guard.mp (u t ht)).2)
    have xz' : f x < z := W.valid xz
    have gg : All W C (insert (f x) U) :=
      (Finset.forall_mem_insert _ _ _).mpr ⟨g.1,fun t ht => (Fits.guard.mp (u t ht)).1⟩
    obtain ⟨T,p,w,sT⟩ := H.many xz (Finset.mem_insert_self ..) gg
      ((Finset.forall_mem_insert _ _ _).mpr ⟨xz',l⟩) ((Finset.forall_mem_insert _ _ _).mpr
        ⟨le_rfl,fun t ht => le_of_lt (W.valid (Fits.guard.mp (u t ht)).2)⟩) n
    exact ⟨z,⟨y,Finset.mem_insert_of_mem hy,zy⟩,gz,T,p,
      fun t ht => (w t ht).trans xz',sT.down hn.le⟩

/-- An edge at a higher level supplies a new sender at any lower level. -/
theorem send (e : W.edge q x y) (l : L j q) (g : Fits W C x) :
    ∃ v, Fits W C v ∧ W.edge j v x := by
  obtain ⟨f,_,p,_,t⟩ := reflect e (S:={x}) (Finset.mem_singleton_self x)
    (C:=C) (by simpa [All]) (by simpa [Below] using W.valid e) {j}
  exact ⟨f x,p _ (by simp),t j (by simp) l⟩

theorem Strong.step (s : Strong W S a) (g : All W C S) (l : b < a) :
    ∃ z : X, (∃ y ∈ S, z ≤ y) ∧ Fits W C z ∧
      ∃ T : Finset X, All W C T ∧ Below T z ∧ Strong W T b := by
  rw [Strong] at s
  obtain ⟨J,h⟩ := s
  have c : Copy W J S id := ⟨fun _ _ _ _ t => t,fun _ _ _ _ _ _ t => t⟩
  have v := h id c C
  rw [Finset.image_id] at v
  exact v g b l

theorem Strong.bound [WellFoundedLT X] (s : Strong W S a) (g : All W C S)
    (u : ∀ y ∈ S, typein ((· < ·) : X → X → Prop) y < b) : a ≤ b := by
  induction a using WellFoundedLT.induction generalizing S b with
  | ind a ih =>
    apply le_of_forall_lt
    intro d hd
    obtain ⟨z,⟨y,hy,zy⟩,_,T,t,v,sT⟩ := s.step g hd
    let r := ((· < ·) : X → X → Prop)
    have l : typein r z ≤ typein r y := by
      rcases zy.eq_or_lt with h|h
      · exact le_of_eq (congrArg (typein r) h)
      exact ((typein_lt_typein r).mpr h).le
    exact (ih d hd sT t (fun x hx => (typein_lt_typein r).mpr (v _ hx))).trans_lt
      (l.trans_lt (u _ hy))

/-- The extra requirements must hold at the anchor and follow all its
level-k edges inside the original environment. -/
def Extends (W : Static L ((· < ·) : X → X → Prop)) (C D : Env X) (k : ℕ) (x : X) :=
  Fits W D x ∧ ∀ y, Fits W C y → W.edge k x y → Fits W D y

def Room (W : Static L ((· < ·) : X → X → Prop)) (C : Env X) (k : ℕ) (x z : X) (a : Ordinal.{0}) :=
  ∀ D, Extends W C D k x → ∃ T, All W D T ∧ Below T z ∧ Strong W T (a+1)

variable {D : Env X} {I : Finset X} {θ : Ordinal.{0}}

theorem Extends.after (h : Extends W C D k x) (e : W.edge k y x) (b : Below I x) :
    Extends W C ((D.guard k y).more I) k x := by
  refine ⟨Fits.more.mpr ⟨Fits.guard.mpr ⟨h.1,e⟩,b⟩,fun t ht r => ?_⟩
  exact Fits.more.mpr ⟨Fits.guard.mpr ⟨h.2 _ ht r,W.trans e r⟩,fun s hs => (b _ hs).trans (W.valid r)⟩

theorem Room.start (e : W.edge k x z) : Room W C k x z 0 := by
  intro D g
  exact ⟨{x},by simpa [All] using g.1,by simpa [Below] using W.valid e,by rw [zero_add];exact .one⟩

theorem grow (e : W.edge k x z) (s : Strong W (insert x S) a) (pos : 0 < a)
    (d : ∀ t ∈ S, W.edge k x t) (b : Below S z) (g : All W C (insert x S)) :
    ∃ T, All W C T ∧ Below T z ∧ Strong W T (a+1+1) := by
  obtain ⟨T,v,t,u⟩ := s.many e (Finset.mem_insert_self ..) g
    ((Finset.forall_mem_insert _ _ _).mpr ⟨W.valid e,b⟩)
    ((Finset.forall_mem_insert _ _ _).mpr ⟨le_rfl,fun y hy => (W.valid (d y hy)).le⟩) 2
  rw [Nat.cast_ofNat,Ordinal.mul_two] at u
  have u' := u.down (Order.succ_le_iff.mpr (lt_add_of_pos_right a pos))
  exact ⟨T ∪ {x},Finset.forall_mem_union.mpr ⟨v,by simpa using g _ (Finset.mem_insert_self ..)⟩,
    Finset.forall_mem_union.mpr ⟨fun y hy => (t y hy).trans (W.valid e),by simpa using W.valid e⟩,
    u'.add .one (by simpa using t)⟩

theorem Room.succ (e : W.edge k x z) (s : Strong W (insert x S) a) (pos : 0 < a)
    (d : ∀ t ∈ S, W.edge k x t) (b : Below S z) (g : All W C S) : Room W C k x z (a+1) := by
  intro D h
  exact grow e s pos d b ((Finset.forall_mem_insert ..).mpr ⟨h.1,fun t ht => h.2 t (g _ ht) (d _ ht)⟩)

def Index (W : Static L ((· < ·) : X → X → Prop)) (q : ℕ) (x : X)
    (I : Finset X) (θ : Ordinal.{0}) :=
  Strong W I (θ + 1) ∧ ∀ y ∈ I, W.edge q x y

theorem Index.reduce (idx : Index W q x I θ) (l : L k q) (g : All W C (insert x I))
    (β : Set.Iio θ) : ∃ v J, All W C (insert v J) ∧ W.edge k v x ∧ Below J x ∧ Index W q v J β.val := by
  obtain ⟨w,_,h,U,d,b,s⟩ := idx.1.step (C:=C.guard q x)
    (fun t ht => Fits.guard.mpr ⟨g t (Finset.mem_insert_of_mem ht),idx.2 t ht⟩) (Order.succ_lt_succ β.property)
  have e := (Fits.guard.mp h).2
  have eu := fun t ht => (Fits.guard.mp (d t ht)).2
  obtain ⟨A,r⟩ := s.support
  obtain ⟨f,c,p,u,t⟩ := reflect e (S:=insert x U) (Finset.mem_insert_self ..)
    (C:=C) ((Finset.forall_mem_insert _ _ _).mpr
      ⟨g _ (Finset.mem_insert_self ..),fun y hy => (Fits.guard.mp (d y hy)).1⟩)
    ((Finset.forall_mem_insert _ _ _).mpr ⟨W.valid e,b⟩) (insert k (insert q A))
  rw [Finset.image_insert] at p u
  refine ⟨f x,U.image f,p,t _ (by simp) l,
    fun y hy => u y (Finset.mem_insert_of_mem hy),r f (c.restrict
      ((Finset.subset_insert ..).trans (Finset.subset_insert ..)) (Finset.subset_insert ..)),?_⟩
  intro y hy0
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hy0
  exact c.keep _ (by simp) _ (Finset.mem_insert_self ..) _ (Finset.mem_insert_of_mem hy) (eu y hy)

#print axioms Index.reduce
end
end OrdinalBridge.TbmsLower.Higher
