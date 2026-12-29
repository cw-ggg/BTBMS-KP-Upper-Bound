import OrdinalBridge.High.Hierarchy

/-! Simultaneous guards let the base function itself use lower reflection levels. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher
open Ordinal TBMS.PTO
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x z : X} {I S : Finset X}
  {k q j : ℕ} {θ a : Ordinal.{0}} {C : Env X} {F : Seed}

def Pays (W : Static L ((· < ·) : X → X → Prop)) (k : ℕ) (F : Seed) :=
  ∀ {x S a}, Strong W S (a+1) → (∀ t ∈ S, W.edge k x t) → Strong W (insert x S) (F.fn a)

def Raises (W : Static L ((· < ·) : X → X → Prop)) (k q : ℕ) (F : Seed) (θ : Ordinal.{0}) :=
  ∀ {x I S a}, Index W q x I θ → Strong W S (a + 1) →
    (∀ t ∈ S, W.edge k x t ∧ Below I t) → Strong W (insert x (I ∪ S)) (psi F θ a)

theorem Room.apply (h : Room W C k x z a) (idx : Index W q x I θ) (l : L k q)
    (e : W.edge k x z) (b : All W C I) (β : Set.Iio θ) (f : Raises W k q F β.val) :
    Room W C k x z (subFn F θ β a) := by
  intro D g
  have r : All W D (insert x I) := (Finset.forall_mem_insert ..).mpr
    ⟨g.1,fun t ht => g.2 _ (b _ ht) (W.weaken (idx.2 _ ht) l)⟩
  obtain ⟨v,J,p,vx,bj,u⟩ := idx.reduce l r β
  obtain ⟨S,d,bz,s⟩ := h _ (g.after vx bj)
  have w (t) (ht : t ∈ S) := Fits.more.mp (d t ht)
  have arg (t) (ht : t ∈ S) := And.intro (Fits.guard.mp (w t ht).1).2 (w t ht).2
  have all : All W D (insert v (J ∪ S)) := by
    rw [←Finset.insert_union]
    exact Finset.forall_mem_union.mpr ⟨p,fun t ht => (Fits.guard.mp (w _ ht).1).1⟩
  obtain ⟨A,dA,tA,sA⟩ := grow (W.trans vx e) (f u s arg) (psi_positive ..)
    (Finset.forall_mem_union.mpr ⟨fun t ht => W.weaken (u.2 _ ht) l,fun t ht => (arg _ ht).1⟩)
    (Finset.forall_mem_union.mpr ⟨fun t ht => (bj _ ht).trans (W.valid e),bz⟩) all
  exact ⟨A,dA,tA,sA.down (Order.lt_succ _).le⟩

theorem Room.fold (h : Room W C k x z a) (idx : Index W q x I θ) (l : L k q)
    (e : W.edge k x z) (b : All W C I) (prev : ∀ β < θ, Raises W k q F β) (w : List (Set.Iio θ)) :
    Room W C k x z (w.foldr (subFn F θ) a) := by
  induction w with
  | nil => exact h
  | cons β w ih => exact ih.apply idx l e b β (prev _ β.property)

set_option maxHeartbeats 800000 in
theorem raises (P : Pays W k F) (l : L k q) (θ : Ordinal.{0}) :
    Raises W k q F θ := by
  induction θ using WellFoundedLT.induction with
  | ind θ prev =>
    intro x I S a idx s d
    by_cases p : θ = 0
    · rw [p,psi_zero]
      exact (P (x:=x) s (fun t ht => (d t ht).1)).mono
        (Finset.insert_subset_insert _ Finset.subset_union_right)
    induction a using WellFoundedLT.induction generalizing x I S with
    | ind a ih =>
      obtain ⟨A,r⟩ := idx.1.support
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
      have idx' : Index W q (f x) (I.image f) θ := by
        refine ⟨r f (c.restrict (Finset.subset_union_left.trans both) iD),?_⟩
        intro t ht
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
        exact c.keep q (by simp) _ mx _ (iD hu) (idx.2 _ hu)
      have good : All W ((C.guard k (f x)).more (I.image f)) (S.image f) := by
        intro t ht
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
        refine Fits.more.mpr ⟨Fits.guard.mpr ⟨g _ (Finset.mem_image_of_mem _ (sD hu)),c.keep k (by simp) _ mx _ (sD hu) (d u hu).1⟩,?_⟩
        intro v hv0
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hv0
        exact c.inc _ (iD hv) _ (sD hu) ((d u hu).2 _ hv)
      obtain ⟨a',w,hw,base⟩ := psi_approx F p hb
      have start : ∃ t < a + 1, a' = 0 ∨ ∃ u < a, t = u + 1 ∧ a' = psi F θ u + 1 := by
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
        apply Room.succ ez (ih t ht idx' sU arg) (psi_positive ..) _ (Finset.forall_mem_union.mpr ⟨iz,bz⟩)
        · exact Finset.forall_mem_union.mpr ⟨gi,fun y hy => (Fits.guard.mp (eu y hy).1).1⟩
        exact Finset.forall_mem_union.mpr ⟨fun y hy => W.weaken (idx'.2 _ hy) l,fun y hy => (arg y hy).1⟩
      obtain ⟨T,t',bt,sT⟩ := room.fold idx' l ez gi prev w C ⟨gx,fun _ h _ => h⟩
      exact ⟨z,⟨y,Finset.image_mono f sD hy,zy⟩,(Fits.guard.mp vz).1,T,t',bt,sT.down (hw.trans (Order.lt_succ _)).le⟩

/-- Use the supplied argument as the Veblen index. Its whole copy goes
before the anchor, leaving the anchor for the zero argument. -/
theorem Room.diagonal (h : Room W C j x z a) (e : W.edge j x z)
    (p : Pays W k F) (l : L k q) (u : L q j) : Room W C j x z (diag F a) := by
  intro D g
  obtain ⟨v,r,vx⟩ := send e u g.1
  have vz := W.trans vx (W.weaken e u)
  obtain ⟨T,d,b,s⟩ := h (D.guard q v) ⟨Fits.guard.mpr ⟨g.1,vx⟩,
    fun y hy xy => Fits.guard.mpr ⟨g.2 _ hy xy,W.trans vx (W.weaken xy u)⟩⟩
  obtain ⟨A,keep⟩ := s.support
  have all : All W D (insert v T) := (Finset.forall_mem_insert ..).mpr
    ⟨r,fun y hy => (Fits.guard.mp (d _ hy)).1⟩
  obtain ⟨f,c,t,y,o⟩ := reflect vz (Finset.mem_insert_self ..) all
    ((Finset.forall_mem_insert ..).mpr ⟨W.valid vz,b⟩) (insert k (insert q A))
  rw [Finset.image_insert] at t y
  have idx : Index W q (f v) (T.image f) a := by
    refine ⟨keep f (c.restrict ((Finset.subset_insert ..).trans (Finset.subset_insert ..)) (Finset.subset_insert ..)),?_⟩
    intro w hw
    obtain ⟨w,ht,rfl⟩ := Finset.mem_image.mp hw
    exact c.keep q (by simp) _ (Finset.mem_insert_self ..) _ (Finset.mem_insert_of_mem ht) (Fits.guard.mp (d _ ht)).2
  have fv := o _ (by simp) l
  have arg : ∀ w ∈ ({v} : Finset X), W.edge k (f v) w ∧ Below (T.image f) w := by
    simpa using And.intro fv (show Below (T.image f) v from fun w hw => y _ (Finset.mem_insert_of_mem hw))
  have v0 : Strong W {v} (0+1) := by rw [zero_add];exact .one
  have out := raises p l _ idx v0 arg
  have good : All W D (insert (f v) (T.image f ∪ {v})) := by
    rw [←Finset.insert_union];exact Finset.forall_mem_union.mpr ⟨t,by simpa [All]⟩
  obtain ⟨B,m,n,w⟩ := grow (W.trans fv (W.weaken vz l)) out (psi_positive ..)
    (Finset.forall_mem_union.mpr ⟨fun w hw => W.weaken (idx.2 _ hw) l,by simpa⟩)
    (Finset.forall_mem_union.mpr ⟨fun w hw => (y _ (Finset.mem_insert_of_mem hw)).trans (W.valid vz),
      by simpa [Below] using W.valid vz⟩) good
  exact ⟨B,m,n,w.down (Order.lt_succ _).le⟩

theorem Pays.bump (p : Pays W k F) (l : L k q) (u : L q j) : Pays W j (Higher.bump F) := by
  intro x S a s e
  change Strong W (insert x S) (enumerator F a)
  induction a using WellFoundedLT.induction generalizing x S with
  | ind a ih =>
    obtain ⟨K,d⟩ := s.support
    rw [Strong]
    refine ⟨insert j K,fun f c C g b hb => ?_⟩
    rw [Finset.image_insert] at g ⊢
    have fx := g _ (Finset.mem_insert_self ..)
    have good : All W (C.guard j (f x)) (S.image f) := by
      intro y hy
      refine Fits.guard.mpr ⟨g _ (Finset.mem_insert_of_mem hy),?_⟩
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
      exact c.keep _ (Finset.mem_insert_self ..) _ (Finset.mem_insert_self ..) _ (Finset.mem_insert_of_mem ht) (e t ht)
    obtain ⟨a',n,hn,base⟩ := enum_approx F hb
    have start : ∃ r < a + 1, a' = 0 ∨ ∃ v < a, r = v + 1 ∧ a' = enumerator F v + 1 := by
      rcases base with h0|⟨r,hr,h0⟩
      · exact ⟨0,bot_le.trans_lt (Order.lt_succ a),.inl h0⟩
      exact ⟨r+1,Order.succ_lt_succ hr,.inr ⟨r,hr,rfl,h0⟩⟩
    obtain ⟨r,hr,b0⟩ := start
    obtain ⟨z,⟨y,hy,zy⟩,v,U,g',bz,sU⟩ := (d f (c.restrict (Finset.subset_insert ..)
      (Finset.subset_insert ..))).step good hr
    have ex := (Fits.guard.mp v).2
    have eu := fun t ht => (Fits.guard.mp (g' t ht)).2
    have supply : Room W C j (f x) z a' := by
      rcases b0 with h0|⟨i,hi,rfl,h0⟩
      · rw [h0];exact .start ex
      rw [h0]
      exact .succ ex (ih i hi sU eu) (enum_pos ..) eu bz (fun t ht => (Fits.guard.mp (g' t ht)).1)
    have it (m : ℕ) : Room W C j (f x) z ((diag F)^[m] a') := by
      induction m with
      | zero => exact supply
      | succ m im => rw [Function.iterate_succ_apply'];exact im.diagonal ex p l u
    obtain ⟨A,o,t,w⟩ := it n C ⟨fx,fun _ h _ => h⟩
    exact ⟨z,⟨y,Finset.mem_insert_of_mem hy,zy⟩,(Fits.guard.mp v).1,A,o,t,
      w.down (hn.trans (Order.lt_succ _)).le⟩

#print axioms Pays.bump

def seed (n : ℕ) := bump^[n] powerSeed

theorem pay_seed (I : Beyond.Levels L) (n : ℕ) : Pays W (I.i (2*n)) (seed n) := by
  induction n with
  | zero =>
    intro x S a s e
    exact (s.down (Order.lt_succ a).le).power e
  | succ n ih =>
    rw [Nat.mul_succ,seed,Function.iterate_succ_apply']
    exact ih.bump (I.lt _) (I.lt _)

theorem pair (e : W.edge q x z) (l : L k q) (g : Fits W C x) :
    ∃ u v, Fits W C u ∧ Fits W C v ∧ W.edge k u v ∧ W.edge k v x := by
  obtain ⟨u,p,r⟩ := send e l g
  obtain ⟨v,s,t⟩ := send e l (Fits.guard.mpr ⟨g,r⟩)
  exact ⟨u,v,p,(Fits.guard.mp s).1,(Fits.guard.mp s).2,t⟩

variable [IsWellOrder ℕ L]

theorem height (e : W.edge q x z) (h : a ≤ typein L q) : Strong W {x,z} a := by
  induction a using WellFoundedLT.induction generalizing x z q with
  | ind a ih =>
    rw [Strong]
    refine ⟨{q},fun f c C g b hb => ?_⟩
    obtain ⟨j,hj⟩ := typein_surj L ((hb.trans_le h).trans (typein_lt_type _ _))
    have l := (typein_lt_typein L).mp (hj.trans_lt (hb.trans_le h))
    have e' := c.keep q (by simp) x (by simp) z (by simp) e
    have m : f x ∈ ({x,z} : Finset X).image f := by simp
    obtain ⟨u,v,p,r,uv,vx⟩ := pair e' l (g _ m)
    exact ⟨f x,⟨_,m,le_rfl⟩,g _ m,{u,v},by simp [All,p,r],
      by simp [Below,W.valid vx,W.valid (W.trans uv vx)],ih b hb uv hj.ge⟩

def Paid (f : ℕ → Seed) := ∀ {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop} [IsWellOrder ℕ L]
    {W : Static L ((· < ·) : X → X → Prop)} (I : Beyond.Levels L) (n : ℕ), ∃ m, Pays W (I.i m) (f n)

variable {f : ℕ → Seed}

theorem static_bound (p : Paid f) {Y : Type} {R : Y → Y → Prop} [w : IsWellOrder Y R] (W : Static L R)
    (ha : ω+(a+1)+1 < type L) : (⨆ n, (f n).fn a) ≤ type R := by
  letI o := IsWellOrder.linearOrder R
  letI wf : WellFoundedLT Y := ⟨w.wf⟩
  obtain ⟨r,hr⟩ := typein_surj L ha
  have hi : ω+(a+1) < typein L r := (Order.lt_succ _).trans_eq hr.symm
  obtain ⟨q,hq⟩ := typein_surj L (hi.trans (typein_lt_type _ _))
  have qr := (typein_lt_typein L).mp (hq.trans_lt hi)
  have small (n : ℕ) : (n : Ordinal.{0}) < typein L q :=
    (natCast_lt_omega0 n).trans_le (le_self_add.trans_eq hq.symm)
  choose i eq using fun n => typein_surj L ((small n).trans (typein_lt_type _ _))
  let I : Beyond.Levels L := ⟨i,fun n => (typein_lt_typein L).mp (by rw [eq,eq];simp)⟩
  let C : Env Y := ⟨∅,∅,by simp⟩
  obtain ⟨u,v,_,_,uv,vp⟩ := pair (W.initial r) qr (C:=C) (by simp [Fits,C])
  have s := height vp (show a+1 ≤ typein L q from le_add_self.trans_eq hq.symm)
  apply Ordinal.iSup_le_iff.mpr
  intro n
  obtain ⟨m,z⟩ := p (W:=W) I n
  have l := (typein_lt_typein L).mp ((eq m).trans_lt (small _))
  exact (z (x:=u) s (by simp [I,W.weaken uv l,W.weaken (W.trans uv vp) l])).bound
    (C:=C) (by simp [All,Fits,C]) (fun _ _ => typein_lt_type R _)

theorem uniform_lt (p : Paid f) (ha : a < type Before) : (⨆ n, (f n).fn a) < type Before := by
  have o := one_lt_omega0.trans Tower.omega_lt
  have l := delta_add (delta_add Tower.omega_lt (delta_add (ha.trans_eq native_delta) o)) o
  obtain ⟨n,hn⟩ := Tower.exists_gt l
  letI : IsWellOrder ℕ (Fair.Lt (Tower.rel n)) := Tower.wo (n+1)
  exact ((static_bound p (Fair.witness (Tower.rel n)) hn).trans_lt (Tower.below (n+1))).trans_eq native_delta.symm

#print axioms uniform_lt
end
end OrdinalBridge.TbmsLower.Higher
