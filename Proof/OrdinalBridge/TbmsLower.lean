import OrdinalBridge.Upstream

/-! Lower bounds for the static reflection tower of native TBMS. -/
set_option autoImplicit false

namespace OrdinalBridge.TbmsLower
open Ordinal TBMS.PTO OneY.PairPTO
open scoped Ordinal
noncomputable section

abbrev eps : Ordinal.{0} → Ordinal.{0} := deriv (fun x => ω ^ x)

section Graph
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  (W : Static L ((· < ·) : X → X → Prop)) (k : ℕ)

/-- A copy preserves order and all positive atoms on the indicated levels. -/
structure Copy (J : Finset ℕ) (S : Finset X) (f : X → X) : Prop where
  inc : ∀ x ∈ S, ∀ y ∈ S, x < y → f x < f y
  keep : ∀ i ∈ J, ∀ x ∈ S, ∀ y ∈ S, W.edge i x y → W.edge i (f x) (f y)

/-- An arbitrary finite external prefix and its distinguished guards. -/
structure Front (X : Type) where
  pts : Finset X
  guards : Finset X
  sub : guards ⊆ pts

def Fits (C : Front X) (x : X) : Prop :=
  (∀ y ∈ C.pts, y < x) ∧ (∀ y ∈ C.guards, W.edge k y x)

def All (C : Front X) (S : Finset X) : Prop := ∀ x ∈ S, Fits W k C x

def Below (S : Finset X) (z : X) : Prop := ∀ x ∈ S, x < z

def Front.more (C : Front X) (S : Finset X) : Front X :=
  ⟨C.pts ∪ S, C.guards, C.sub.trans Finset.subset_union_left⟩

def Front.guard (C : Front X) (x : X) : Front X :=
  ⟨insert x C.pts, insert x C.guards, Finset.insert_subset_insert x C.sub⟩

/-- Strength is uniform in every copy of a finite diagram. The bound on `z`
uses a point of the copy, so a greatest ambient element causes no exception. -/
def Strong (S : Finset X) (a : Ordinal.{0}) : Prop :=
  ∃ J : Finset ℕ, ∀ (f : X → X), Copy W J S f → ∀ C : Front X,
    All W k C (S.image f) → ∀ b < a,
    ∃ z : X, (∃ y ∈ S.image f, z ≤ y) ∧ Fits W k C z ∧
      ∃ T : Finset X, All W k C T ∧ Below T z ∧ Strong T b
termination_by a

variable {W k} {J K : Finset ℕ} {C : Front X} {x y z : X} {f : X → X}
  {S T : Finset X} {a b : Ordinal.{0}}

theorem Copy.restrict (h : Copy W J S f) (j : K ⊆ J) (s : T ⊆ S) : Copy W K T f :=
  ⟨fun x hx y hy => h.inc x (s hx) y (s hy),
   fun i hi x hx y hy => h.keep i (j hi) x (s hx) y (s hy)⟩

theorem Fits.more : Fits W k (C.more S) x ↔ Fits W k C x ∧ Below S x := by
  simp only [Fits, Front.more, Finset.forall_mem_union, Below]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

theorem Fits.guard : Fits W k (C.guard y) x ↔ Fits W k C x ∧ W.edge k y x := by
  simp only [Fits, Front.guard, Finset.forall_mem_insert]
  exact ⟨fun h => ⟨⟨h.1.2,h.2.2⟩,h.2.1⟩,fun h => ⟨⟨W.valid h.2,h.1.1⟩,h.2,h.1.2⟩⟩

theorem Strong.zero : Strong W k S 0 := by
  rw [Strong]
  exact ⟨∅,fun _ _ _ _ _ h => (not_lt_of_ge bot_le h).elim⟩

theorem Strong.down (h : Strong W k S a) (l : b ≤ a) : Strong W k S b := by
  rw [Strong] at h ⊢
  obtain ⟨J,s⟩ := h
  exact ⟨J,fun f c C t d hd => s f c C t d (hd.trans_le l)⟩

theorem Strong.support (h : Strong W k S a) :
    ∃ J, ∀ f, Copy W J S f → Strong W k (S.image f) a := by
  rw [Strong] at h
  obtain ⟨J,s⟩ := h
  refine ⟨J,fun f c => ?_⟩
  rw [Strong]
  refine ⟨J,fun g d => ?_⟩
  rw [Finset.image_image]
  have m := fun (x : X) (hx : x ∈ S) => Finset.mem_image_of_mem f hx
  exact s (g ∘ f) ⟨fun x hx y hy l => d.inc _ (m x hx) _ (m y hy) (c.inc _ hx _ hy l),
    fun i hi x hx y hy e => d.keep i hi _ (m x hx) _ (m y hy) (c.keep i hi _ hx _ hy e)⟩

theorem Strong.one : Strong W k {x} 1 := by
  rw [Strong]
  refine ⟨∅,fun f _ C t b hb => ?_⟩
  have m : f x ∈ ({x} : Finset X).image f := by simp
  rw [Order.lt_one_iff] at hb
  subst b
  exact ⟨f x,⟨_,m,le_rfl⟩,t _ m,∅,by simp [All],by simp [Below],.zero⟩

/-- Independent consecutive diagrams add their strengths in order. -/
theorem Strong.add (s : Strong W k S a) (t : Strong W k T b)
    (st : ∀ y ∈ T, Below S y) : Strong W k (S ∪ T) (a + b) := by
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
    have good : All W k (C.more (S.image f)) (T.image f) := by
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
theorem reflect (e : W.edge q x z) (m : x ∈ S) (g : All W k C S)
    (b : Below S z) (J : Finset ℕ) :
    ∃ f, Copy W J S f ∧ All W k C (S.image f) ∧ Below (S.image f) x ∧
      ∀ j ∈ J, L j q → W.edge j (f x) x := by
  let D := C.pts ∪ S
  let E := D.orderIsoOfFin rfl
  let c : D := ⟨x,Finset.mem_union_right _ m⟩
  let F (i : Fin D.card) := (E i).val
  have rd (t : D) : F (E.symm t) = t.val := congrArg Subtype.val (E.apply_symm_apply t)
  have bd (t : D) : t.val < z := by
    rcases Finset.mem_union.mp t.property with h|h
    · exact ((g _ m).1 _ h).trans (W.valid e)
    · exact b _ h
  obtain ⟨G,inc,small,fix,keep,top⟩ := W.reflect F (E.symm c) (θ:=q) (u:=z) (insert k J)
    (fun _ _ l => E.strictMono l) (fun i => bd (E i)) (by rw [rd]; exact e)
  rw [rd] at small top
  let f (t : X) := if h : t ∈ D then G (E.symm ⟨t,h⟩) else t
  have val (t : X) (h : t ∈ D) : f t = G (E.symm ⟨t,h⟩) := dif_pos h
  have copy : Copy W (insert k J) D f := by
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
  refine ⟨f,copy.restrict (Finset.subset_insert _ _) right,?_,?_,?_⟩
  · intro u hu
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
    constructor
    · intro w hw
      exact (fixed w hw).symm.trans_lt (copy.inc _ (left hw) _ (right ht) ((g _ ht).1 _ hw))
    · intro w hw
      have p := copy.keep k (Finset.mem_insert_self ..) _ (left (C.sub hw)) _ (right ht)
        ((g _ ht).2 _ hw)
      rwa [fixed w (C.sub hw)] at p
  · intro u hu
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
    rw [val t (right ht)]
    exact small _
  · intro i hi l
    rw [val x (right m)]
    exact top i (Finset.mem_insert_of_mem hi) l _ (by rw [rd]; exact W.weaken e l)

/-- Repeat a reflected diagram after the preceding copies, still below the cut. -/
theorem Strong.many (s : Strong W k S a) (e : W.edge q x z) (m : x ∈ S)
    (g : All W k C S) (b : Below S z) (lo : ∀ t ∈ S, x ≤ t) (n : ℕ) :
    ∃ T, All W k C T ∧ Below T x ∧ Strong W k T (a * n) := by
  obtain ⟨J,d⟩ := s.support
  induction n with
  | zero => rw [Nat.cast_zero,mul_zero]; exact ⟨∅,by simp [All],by simp [Below],.zero⟩
  | succ n ih =>
    obtain ⟨T,v,l,u⟩ := ih
    have g' : All W k (C.more T) S := fun t ht =>
      Fits.more.mpr ⟨g _ ht,fun y hy => (l y hy).trans_le (lo t ht)⟩
    obtain ⟨f,c,p,r,_⟩ := reflect e m g' b J
    rw [Nat.cast_succ,mul_add_one]
    exact ⟨T ∪ S.image f,Finset.forall_mem_union.mpr ⟨v,fun y hy => (Fits.more.mp (p y hy)).1⟩,
      Finset.forall_mem_union.mpr ⟨l,r⟩,u.add (d f c) (fun y hy => (Fits.more.mp (p y hy)).2)⟩

theorem Strong.mono (s : Strong W k S a) (st : S ⊆ T) : Strong W k T a := by
  rw [Strong] at s ⊢
  obtain ⟨J,d⟩ := s
  refine ⟨J,fun f c C g b hb => ?_⟩
  have sub : S.image f ⊆ T.image f := Finset.image_mono f st
  obtain ⟨z,⟨y,hy,zy⟩,v⟩ := d f (c.restrict le_rfl st) C (fun y hy => g _ (sub hy)) b hb
  exact ⟨z,⟨y,sub hy,zy⟩,v⟩

/-- A new guard pointing to the diagram raises its strength from `a` to `ω ^ a`. -/
theorem Strong.power (s : Strong W k S a) (e : ∀ y ∈ S, W.edge k x y) :
    Strong W k (insert x S) (ω ^ a) := by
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
    have good : All W k (C.guard (f x)) (S.image f) := by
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
    have gg : All W k C (insert (f x) U) :=
      (Finset.forall_mem_insert _ _ _).mpr ⟨g.1,fun t ht => (Fits.guard.mp (u t ht)).1⟩
    obtain ⟨T,p,w,sT⟩ := H.many xz (Finset.mem_insert_self ..) gg
      ((Finset.forall_mem_insert _ _ _).mpr ⟨xz',l⟩) ((Finset.forall_mem_insert _ _ _).mpr
        ⟨le_rfl,fun t ht => le_of_lt (W.valid (Fits.guard.mp (u t ht)).2)⟩) n
    exact ⟨z,⟨y,Finset.mem_insert_of_mem hy,zy⟩,gz,T,p,
      fun t ht => (w t ht).trans xz',sT.down hn.le⟩

/-- An edge at a higher level supplies a new sender at any lower level. -/
theorem send (e : W.edge q x y) (l : L j q) (g : Fits W k C x) :
    ∃ v, Fits W k C v ∧ W.edge j v x := by
  obtain ⟨f,_,p,_,t⟩ := reflect e (S:={x}) (Finset.mem_singleton_self x)
    (C:=C) (k:=k) (by simpa [All]) (by simpa [Below] using W.valid e) {j}
  exact ⟨f x,p _ (by simp),t j (by simp) l⟩

theorem split (e : W.edge q x y) (l : L j q) (v : W.edge j z x) :
    ∃ w, W.edge j z w ∧ W.edge j w x := by
  let D : Front X := ⟨{z},{z},le_rfl⟩
  obtain ⟨w,h,r⟩ := send e l (C:=D) (k:=j) (by simp [Fits,D,W.valid v,v])
  exact ⟨w,h.2 _ (Finset.mem_singleton_self z),r⟩

theorem Fits.next (g : Fits W k C x) (e : W.edge k x y) : Fits W k C y :=
  ⟨fun t ht => (g.1 t ht).trans (W.valid e),fun t ht => W.trans (g.2 t ht) e⟩

/-- A short lower-level chain gives the initial successor. Further senders
serve as guards and realize any finite tower of powers of omega. -/
theorem towers (h : ∀ u v, W.edge j u v → Strong W k {u,v} a)
    (l : L j q) (lo : ∀ u v, W.edge j u v → W.edge k u v)
    (e : W.edge q x y) (g : Fits W k C x) (n : ℕ) :
    ∃ S, All W k C S ∧ Below S x ∧
      Strong W k S ((fun d : Ordinal => ω ^ d)^[n] (Order.succ a)) := by
  induction n generalizing C with
  | zero =>
    obtain ⟨v,p,vx⟩ := send e l g
    obtain ⟨w,vw,wx⟩ := split e l vx
    obtain ⟨t,wt,tx⟩ := split e l wx
    have r := p.next (lo _ _ vw)
    have s := r.next (lo _ _ wt)
    have vt := W.trans vw wt
    refine ⟨{v,w} ∪ {t},?_,?_,?_⟩
    · simp [All,p,r,s]
    · simp [Below,W.valid vx,W.valid wx,W.valid tx]
    · rw [Function.iterate_zero_apply,Order.succ_eq_add_one]
      exact (h _ _ vw).add .one (by simp [Below,W.valid vt,W.valid wt])
  | succ n ih =>
    obtain ⟨v,p,vx⟩ := send e l g
    obtain ⟨S,d,b,s⟩ := ih (Fits.guard.mpr ⟨g,lo _ _ vx⟩)
    rw [Function.iterate_succ_apply']
    exact ⟨insert v S,(Finset.forall_mem_insert _ _ _).mpr
      ⟨p,fun t ht => (Fits.guard.mp (d t ht)).1⟩,
      (Finset.forall_mem_insert _ _ _).mpr ⟨W.valid vx,b⟩,
      s.power (fun t ht => (Fits.guard.mp (d t ht)).2)⟩

/-- Passing to a higher level gives the next epsilon number. -/
theorem jump (h : ∀ u v, W.edge j u v → Strong W k {u,v} a)
    (l : L j q) (lo : ∀ u v, W.edge j u v → W.edge k u v)
    (e : W.edge q x y) : Strong W k {x,y} (epsilonAbove a) := by
  rw [Strong]
  refine ⟨{q},fun f c C g b hb => ?_⟩
  have e' := c.keep q (by simp) x (by simp) y (by simp) e
  have m : f x ∈ ({x,y} : Finset X).image f := by simp
  obtain ⟨n,hn⟩ := Ordinal.lt_nfp_iff.mp hb
  obtain ⟨S,p,r,s⟩ := towers h l lo e' (g _ m) n
  exact ⟨f x,⟨_,m,le_rfl⟩,g _ m,S,p,r,s.down hn.le⟩

theorem Strong.step (s : Strong W k S a) (g : All W k C S) (l : b < a) :
    ∃ z : X, (∃ y ∈ S, z ≤ y) ∧ Fits W k C z ∧
      ∃ T : Finset X, All W k C T ∧ Below T z ∧ Strong W k T b := by
  rw [Strong] at s
  obtain ⟨J,h⟩ := s
  have c : Copy W J S id := ⟨fun _ _ _ _ t => t,fun _ _ _ _ _ _ t => t⟩
  have v := h id c C
  rw [Finset.image_id] at v
  exact v g b l

variable [IsWellOrder ℕ L]

/-- At rank strictly above `a`, a single edge has strength at least `ε_a`.
At a limit the singleton support `{q}` works uniformly for every smaller rank. -/
theorem edge_eps (hk : typein L k = 0) (ha : a < typein L q) (e : W.edge q x y) :
    Strong W k {x,y} (eps a) := by
  induction a using Ordinal.limitRecOn generalizing q x y with
  | zero =>
    have l := (typein_lt_typein L).mp (hk.trans_lt ha)
    have s : Strong W k {x,y} (epsilonAbove 0) := jump (fun _ _ _ => .zero) l
      (fun _ _ p => p) e
    apply s.down
    rw [eps,deriv_zero_right]
    exact Ordinal.nfp_monotone (isNormal_opow one_lt_omega0).monotone bot_le
  | add_one a ih =>
    obtain ⟨j,hj⟩ := typein_surj L (ha.trans (typein_lt_type L q))
    have l := (typein_lt_typein L).mp (hj.trans_lt ha)
    have u : a < typein L j := (Order.lt_succ a).trans_eq hj.symm
    have v := (typein_lt_typein L).mp (hk.trans_lt (bot_le.trans_lt u))
    rw [eps,deriv_add_one]
    exact jump (fun _ _ p => ih u p) l (fun _ _ p => W.weaken p v) e
  | limit a la ih =>
    rw [Strong]
    refine ⟨{q},fun f c C g b hb => ?_⟩
    have e' := c.keep q (by simp) x (by simp) y (by simp) e
    rw [eps,deriv_limit _ la,Ordinal.lt_iSup_iff] at hb
    obtain ⟨r,hr⟩ := hb
    rw [Finset.image_insert,Finset.image_singleton] at g ⊢
    exact (ih _ r.property (r.property.trans ha) e').step g hr

omit [IsWellOrder ℕ L] in
theorem Strong.bound [WellFoundedLT X] (s : Strong W k S a) (g : All W k C S)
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

end Graph

/-- The type of the reflected order bounds the epsilon enumeration on all
indices with at least one further level in the original order. -/
theorem static_eps {X : Type} {R : X → X → Prop} [w : IsWellOrder X R]
    {L : ℕ → ℕ → Prop} [IsWellOrder ℕ L] (W : Static L R) {a : Ordinal.{0}}
    (ha : Order.succ a < type L) : eps a ≤ type R := by
  obtain ⟨q,hq⟩ := typein_surj L ha
  obtain ⟨k,hk⟩ := typein_surj L (show 0 < type L from bot_le.trans_lt ha)
  letI o := IsWellOrder.linearOrder R
  letI wf : WellFoundedLT X := ⟨w.wf⟩
  have u : a < typein L q := (Order.lt_succ a).trans_eq hq.symm
  have s := edge_eps (W:=W) hk u (W.initial q)
  exact s.bound (C:=⟨∅,∅,le_rfl⟩) (by simp [All,Fits]) (fun _ _ => typein_lt_type R _)

open Tower

theorem delta_add {a b : Ordinal.{0}} (ha : a < delta) (hb : b < delta) : a + b < delta := by
  have h := isPrincipal_add_omega0_opow delta
  rw [Tower.fixed] at h
  exact h ha hb

/-- No epsilon-enumerator fixed point hypothesis is used. -/
theorem eps_lt_delta {a : Ordinal.{0}} (ha : a < delta) : eps a < delta := by
  have s : Order.succ a < delta := delta_add ha (one_lt_omega0.trans Tower.omega_lt)
  obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp (show Order.succ a < ⨆ n, Tower.rank n from s)
  letI : IsWellOrder ℕ (Fair.Lt (Tower.rel n)) := Tower.wo (n+1)
  exact (static_eps (Fair.witness (Tower.rel n)) hn).trans_lt (Tower.below (n+1))

/-- The native TBMS order type is a fixed point of the epsilon enumeration. -/
theorem tbms_eps_fixed : eps (type Before) = type Before := by
  change eps tbmsType = tbmsType
  rw [native_delta]
  apply le_antisymm _ (isNormal_deriv _).strictMono.le_apply
  have e : eps delta = ⨆ n, eps (Tower.rank n) :=
    (isNormal_deriv (fun x => ω ^ x)).map_iSup bddAbove_of_small
  change eps delta ≤ delta
  rw [e,Ordinal.iSup_le_iff]
  exact fun n => (eps_lt_delta (Tower.below n)).le

open OmegaY.PTO.Gap.Original

theorem nextLimit_le (a : Ordinal.{0}) : nextLimit a ≤ eps (a + ω) := by
  have mono : StrictMono eps := (isNormal_deriv _).strictMono
  have aux (n : ℕ) : epsilonAbove^[n] a ≤ eps (a + n) := by
    induction n with
    | zero => simpa using (show a ≤ eps a from mono.le_apply)
    | succ n ih =>
      rw [Function.iterate_succ_apply',Nat.cast_succ,← add_assoc]
      exact epsilonAbove_le (ih.trans_lt (mono (Order.lt_succ _)))
        (deriv_fp (isNormal_opow one_lt_omega0) _)
  exact Ordinal.iSup_le_iff.mpr fun n => (aux n).trans
    (mono ((add_lt_add_iff_left a).mpr (natCast_lt_omega0 n))).le

theorem nextLimit_lt_tbms {a : Ordinal.{0}} (h : a < type Before) : nextLimit a < type Before := by
  change a < tbmsType at h
  change nextLimit a < tbmsType
  rw [native_delta] at h ⊢
  exact (nextLimit_le a).trans_lt (eps_lt_delta (delta_add h Tower.omega_lt))

open IBLP IBLP.WF030 IBLP.Shift

theorem tbms_peak_lt : R (fromLimit 0 [2,1,1,1,1,1,1,1,2,0,1]) < type Before := by
  rw [Upstream.tbms_peak,from01,YNext.one]
  exact nextLimit_lt_tbms strict_bounds.1

theorem tbms_first_lt : R (run op IBLP.B (List.replicate 8 1)) < type Before := by
  refine lt_trans ?_ tbms_peak_lt
  rw [Upstream.tbms_peak,from01,at01_rank]
  exact Ordinal.lt_iSup_iff.mpr ⟨2,epsilonAbove_lt _⟩

#print axioms tbms_eps_fixed
#print axioms nextLimit_lt_tbms
#print axioms tbms_peak_lt
#print axioms tbms_first_lt

end
end OrdinalBridge.TbmsLower
