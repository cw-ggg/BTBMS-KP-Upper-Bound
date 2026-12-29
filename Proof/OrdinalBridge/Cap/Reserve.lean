import OrdinalBridge.Cap.Cut

/-! Realizing every stack with the same two reflection levels. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi
open Ordinal TBMS.PTO
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z : X} {I J S T : Finset X}
  {k q j : ℕ} {θ a b d : Ordinal.{0}} {C : Env X} {H : Tag W k}
variable {D : Env X} {F : Seed} {v : X}

/-- Lower the Veblen parameter and leave the original reserve available. -/
theorem Mark.reduce (h : Mark H q d θ x S) (g : All W C (insert x S)) (β : Set.Iio θ) :
    ∃ y U A, Mark H q d β.val x A ∧ All W C A ∧ Below A y ∧ W.edge q x y ∧
      Index W q y U d ∧ All W C (insert y U) := by
  obtain ⟨I,y,J,rfl,v,u,o⟩ := h
  have gi : All W C (insert x I) := fun t ht => g _ (Finset.insert_subset_insert _ Finset.subset_union_left ht)
  have good : All W ((C.guard k y).more I) J := fun t ht =>
    Fits.more.mpr ⟨Fits.guard.mpr ⟨g _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ ht)),u.2 _ ht⟩,o t ht⟩
  obtain ⟨z,_,r,T,p,b,s⟩ := u.1.step good (Order.succ_lt_succ β.property)
  have a := fun t ht => Fits.guard.mp (Fits.more.mp (p t ht)).1
  obtain ⟨A,hA,by',gA⟩ := compress v (J:=T) ⟨s,fun _ ht => (a _ ht).2⟩
    (fun _ ht => (Fits.more.mp (p _ ht)).2) (C:=C)
    (by rw [←Finset.insert_union];exact Finset.forall_mem_union.mpr ⟨gi,fun _ ht => (a _ ht).1⟩)
    (Fits.guard.mp (Fits.more.mp r).1).2 (Fits.more.mp r).2 b
  obtain ⟨_,U,rfl,_,_,e,u⟩ := v
  exact ⟨_,_,_,hA,gA,by',e,u,fun _ ht => gi _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ ht))⟩

def HasLevels (W : Static L ((· < ·) : X → X → Prop)) {k q : ℕ} (l : L k q) (d : Ordinal.{0}) :=
  ∀ {H : Tag W k} {F : Seed}, Converts H F → ∀ θ, Converts (marked H l d θ) (level (stack d) F θ)

/-- A high cut after the new reserve supplies the low guard for the next
Veblen index. The copied intermediate point itself pays for argument zero. -/
theorem launch {bnd : X} {l : L k q} (real : HasLevels W l d) (p : Converts H F)
    (h : Room W C k x z a) (e : W.edge k x z) (g : Extends W C D k x)
    (v : Frame H q x I y d) (gi : All W D (insert x I))
    (r : W.edge q y bnd) (i : Below I bnd) :
    ∃ A, All W D A ∧ Below A z ∧ Strong W A (slope (stack d) F a + 1) := by
  obtain ⟨K,t⟩ := v.support
  have xr := W.trans v.high r
  obtain ⟨f,c,gf,bf,yx⟩ := reflect_source l (W.weaken r l) (Finset.mem_insert_of_mem v.mem)
    xr (Finset.mem_insert_self ..) gi ((Finset.forall_mem_insert ..).mpr ⟨W.valid xr,i⟩) K
  rw [Finset.image_insert] at gf bf
  have w := t f c
  have bx : Below (I.image f) x := fun _ ht => bf _ (Finset.mem_insert_of_mem ht)
  obtain ⟨T,u,b,s⟩ := h _ (g.after yx bx)
  have a' := fun t ht => Fits.guard.mp (Fits.more.mp (u t ht)).1
  have yz := W.trans yx e
  obtain ⟨A,m,by',ag⟩ := compress w (J:=T) ⟨s,fun _ ht => (a' _ ht).2⟩
    (fun _ ht => (Fits.more.mp (u _ ht)).2) (C:=D)
    (by rw [←Finset.insert_union];exact Finset.forall_mem_union.mpr ⟨gf,fun _ ht => (a' _ ht).1⟩)
    yz (fun _ ht => (bx _ ht).trans (W.valid e)) b
  have xy := W.weaken w.high l
  have tail : ∀ t ∈ ({f y} : Finset X), W.edge k (f x) t ∧ Below A t := by simpa using And.intro xy by'
  have v0 : Strong W {f y} (0+1) := by rw [zero_add];exact .one
  have out := real p a m v0 tail
  have gu : All W D (insert (f x) (A ∪ {f y})) := by
    simp only [All,Finset.forall_mem_insert,Finset.forall_mem_union,Finset.mem_singleton,forall_eq]
    exact ⟨gf _ (Finset.mem_insert_self ..),ag,gf _ (Finset.mem_insert_of_mem w.mem)⟩
  obtain ⟨B,gB,bB,sB⟩ := grow (W.trans xy yz) out (positive ..)
    (Finset.forall_mem_union.mpr ⟨m.edge l,by simpa⟩)
    (Finset.forall_mem_union.mpr ⟨fun t ht => (by' _ ht).trans (W.valid yz),by simpa [Below] using W.valid yz⟩) gu
  exact ⟨B,gB,bB,sB.down (Order.lt_succ _).le⟩

/-- The next operation consumes only a smaller ordinal from the reserve. -/
theorem apply_level {l : L k q} (prev : ∀ b < d, HasLevels W l b)
    (h : Room W C k x z a) (idx : Mark H q d θ x I) (e : W.edge k x z) (w : All W C I)
    (β : Set.Iio θ) (f : Converts (marked H l d β.val) F) (j : Keys (stack d)) :
    Room W C k x z (((stack d).atKey j).act F a) := by
  intro D g
  have r : All W D (insert x I) := (Finset.forall_mem_insert ..).mpr
    ⟨g.1,fun t ht => g.2 _ (w _ ht) (idx.edge l _ ht)⟩
  obtain ⟨y,U,A,v,gA,ay,xy,i,gu⟩ := idx.reduce r β
  rcases stack_cases j with eq|⟨b,hb,eq⟩
  · rw [eq]
    obtain ⟨K,t⟩ := v.support
    obtain ⟨m,c,p,bj,u⟩ := reflect xy (S:=insert x A) (Finset.mem_insert_self ..) (C:=D)
      ((Finset.forall_mem_insert ..).mpr ⟨g.1,gA⟩)
      ((Finset.forall_mem_insert ..).mpr ⟨W.valid xy,ay⟩) (insert k K)
    rw [Finset.image_insert] at p bj
    have vx := u _ (Finset.mem_insert_self ..) l
    have bj' : Below (A.image m) x := fun _ ht => bj _ (Finset.mem_insert_of_mem ht)
    have u' := t m (c.restrict (Finset.subset_insert ..) le_rfl)
    obtain ⟨S,d,bz,s⟩ := h _ (g.after vx bj')
    have w' (t) (ht : t ∈ S) := Fits.more.mp (d t ht)
    have arg (t) (ht : t ∈ S) := And.intro (Fits.guard.mp (w' t ht).1).2 (w' t ht).2
    have all : All W D (insert (m x) (A.image m ∪ S)) := by
      rw [←Finset.insert_union]
      exact Finset.forall_mem_union.mpr ⟨p,fun t ht => (Fits.guard.mp (w' _ ht).1).1⟩
    obtain ⟨B,dA,tA,sA⟩ := grow (W.trans vx e) (f u' s arg) ((opow_pos _ omega0_pos).trans_le (F.large _))
      (Finset.forall_mem_union.mpr ⟨u'.edge l,fun t ht => (arg _ ht).1⟩)
      (Finset.forall_mem_union.mpr ⟨fun t ht => (bj' _ ht).trans (W.valid e),bz⟩) all
    exact ⟨B,dA,tA,sA.down (Order.lt_succ _).le⟩
  rw [eq]
  obtain ⟨t,_,gt,T,p,bt,s⟩ := i.1.step (C:=D.guard q y)
    (fun _ ht => Fits.guard.mpr ⟨gu _ (Finset.mem_insert_of_mem ht),i.2 _ ht⟩) (Order.succ_lt_succ hb)
  have yt := (Fits.guard.mp gt).2
  have fr : Frame (marked H l d β.val) q x (A ∪ insert y T) y b :=
    ⟨_,_,rfl,v,ay,xy,⟨s,fun _ ht => (Fits.guard.mp (p _ ht)).2⟩⟩
  refine launch (prev b hb) f h e g fr ?_ yt ?_
  · simp only [All,Finset.forall_mem_insert,Finset.forall_mem_union]
    exact ⟨g.1,gA,gu _ (Finset.mem_insert_self ..),fun _ ht => (Fits.guard.mp (p _ ht)).1⟩
  exact Finset.forall_mem_union.mpr ⟨fun _ ht => (ay _ ht).trans (W.valid yt),
    (Finset.forall_mem_insert ..).mpr ⟨W.valid yt,bt⟩⟩

set_option maxHeartbeats 800000 in
theorem hasLevelsStep {l : L k q} (act : ∀ b < d, HasLevels W l b) : HasLevels W l d := by
  let G := stack d
  intro H F P θ
  induction θ using WellFoundedLT.induction with
  | ind θ prev =>
    intro x I S a idx s edges
    change Mark H q d θ x I at idx
    change Strong W _ ((level G F θ).fn a)
    by_cases p : θ = 0
    · rw [p,level_zero]
      obtain ⟨_,y,J,rfl,⟨A,D,rfl,h,_,_,_⟩,_,_⟩ := idx
      exact (P h s (fun t ht => ⟨(edges _ ht).1, fun _ hr => (edges _ ht).2 _ (Finset.mem_union_left _ (Finset.mem_union_left _ hr))⟩)).mono
        (Finset.insert_subset_insert _ (Finset.union_subset_union (Finset.subset_union_left.trans Finset.subset_union_left) le_rfl))
    induction a using WellFoundedLT.induction generalizing x I S with
    | ind a ih =>
      obtain ⟨A,r⟩ := idx.support
      rw [Strong] at s ⊢
      obtain ⟨B,h⟩ := s
      let D := insert x (I ∪ S)
      have iD : I ⊆ D := Finset.subset_union_left.trans (Finset.subset_insert ..)
      have sD : S ⊆ D := Finset.subset_union_right.trans (Finset.subset_insert ..)
      have mx : x ∈ D := Finset.mem_insert_self ..
      refine ⟨insert k (insert q (A ∪ B)),fun f c C g b hb => ?_⟩
      have gx := g _ (Finset.mem_image_of_mem f mx)
      have both : A ∪ B ⊆ insert k (insert q (A ∪ B)) :=
        (Finset.subset_insert ..).trans (Finset.subset_insert ..)
      have idx' := r f (c.restrict (Finset.subset_union_left.trans both)
        (Finset.insert_subset_insert _ Finset.subset_union_left))
      have good : All W ((C.guard k (f x)).more (I.image f)) (S.image f) := by
        intro t ht
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
        refine Fits.more.mpr ⟨Fits.guard.mpr ⟨g _ (Finset.mem_image_of_mem _ (sD hu)),c.keep k (by simp) _ mx _ (sD hu) (edges _ hu).1⟩,?_⟩
        intro v hv0
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hv0
        exact c.inc _ (iD hv) _ (sD hu) ((edges _ hu).2 _ hv)
      obtain ⟨a',w,hw,base⟩ := level_approx (F:=F) (G:=G) p hb
      have start : ∃ t < a + 1, a' = 0 ∨ ∃ u < a, t = u + 1 ∧ a' = (level G F θ).fn u + 1 := by
        rcases base with h|⟨u,hu,h⟩
        · exact ⟨0,bot_le.trans_lt (Order.lt_succ a),.inl h⟩
        exact ⟨u+1,Order.succ_lt_succ hu,.inr ⟨u,hu,rfl,h⟩⟩
      obtain ⟨t,ht0,start'⟩ := start
      obtain ⟨z,⟨y,hy,zy⟩,v,U,u,bz,sU⟩ :=
        h f (c.restrict (Finset.subset_union_right.trans both) sD) _ good t ht0
      obtain ⟨vz,iz⟩ := Fits.more.mp v
      have ez := (Fits.guard.mp vz).2
      have eu (y) (hy : y ∈ U) := Fits.more.mp (u y hy)
      have arg (y) (hy : y ∈ U) := And.intro ((Fits.guard.mp (eu y hy).1).2) (eu y hy).2
      have gi : All W C (I.image f) := fun y hy => g _ (Finset.image_mono f iD hy)
      have room : Room W C k (f x) z a' := by
        rcases start' with h|⟨t,ht,rfl,h⟩
        · rw [h];exact .start ez
        rw [h]
        apply Room.succ ez (ih t ht sU arg idx') (positive ..) _ (Finset.forall_mem_union.mpr ⟨iz,bz⟩)
        · exact Finset.forall_mem_union.mpr ⟨gi,fun y hy => (Fits.guard.mp (eu y hy).1).1⟩
        exact Finset.forall_mem_union.mpr ⟨fun y hy => idx'.edge l _ hy,fun y hy => (arg y hy).1⟩
      have fold (w : List (Set.Iio θ × Keys G)) : Room W C k (f x) z (w.foldr (lower G F θ) a') := by
        induction w with
        | nil => exact room
        | cons β w hw => exact apply_level act hw idx' ez gi β.1 (prev _ β.1.property) β.2
      obtain ⟨T,t',bt,sT⟩ := fold w C ⟨gx,fun _ h _ => h⟩
      exact ⟨z,⟨y,Finset.image_mono f sD hy,zy⟩,(Fits.guard.mp vz).1,T,t',bt,sT.down (hw.trans (Order.lt_succ _)).le⟩


/-- The same two levels suffice for all stack depths. The rank of a finite
reserve now parametrizes depth. -/
theorem hasLevels (W : Static L ((· < ·) : X → X → Prop)) (l : L k q) (d : Ordinal.{0}) :
    HasLevels W l d := by
  induction d using WellFoundedLT.induction with
  | ind _ ih => exact hasLevelsStep ih

#print axioms launch
#print axioms apply_level
#print axioms hasLevels
end
end OrdinalBridge.TbmsLower.Higher.Multi
