import OrdinalBridge.High.Transfinite

/-! A two-step reflection keeps the larger index while replacing the smaller.
The intermediate vertex carries the high incoming edge and low outgoing edges. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher
open Ordinal TBMS.PTO
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z : X} {I J S : Finset X}
  {k q j : ℕ} {θ a b : Ordinal.{0}} {C : Env X} {F : Seed}

structure Tag (W : Static L ((· < ·) : X → X → Prop)) (k : ℕ) where
  ok : X → Finset X → Prop
  support : ∀ {x I}, ok x I → ∃ A, ∀ f, Copy W A (insert x I) f → ok (f x) (I.image f)
  edge : ∀ {x I}, ok x I → ∀ t ∈ I, W.edge k x t

variable {H : Tag W k} {i : ℕ} {G : Rule}

def Record (H : Tag W k) (q : ℕ) (x : X) (S : Finset X) (θ : Ordinal.{0}) : Prop :=
  ∃ I y J, S = I ∪ insert y J ∧ H.ok x I ∧ Below I y ∧ W.edge q x y ∧ Index W k y J θ

theorem Index.support (h : Index W q x I a) :
    ∃ A, ∀ f, Copy W A (insert x I) f → Index W q (f x) (I.image f) a := by
  obtain ⟨A,d⟩ := h.1.support
  refine ⟨insert q A,fun f c => ⟨d f (c.restrict (Finset.subset_insert ..) (Finset.subset_insert ..)),?_⟩⟩
  intro y hy
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
  exact c.keep q (by simp) _ (Finset.mem_insert_self ..) _ (Finset.mem_insert_of_mem ht) (h.2 _ ht)

theorem Record.support (h : Record H q x S θ) :
    ∃ A, ∀ f, Copy W A (insert x S) f → Record H q (f x) (S.image f) θ := by
  obtain ⟨I,y,J,rfl,v,l,e,u⟩ := h
  obtain ⟨A,d⟩ := H.support v
  obtain ⟨B,r⟩ := u.support
  refine ⟨insert q (A ∪ B),fun f c => ?_⟩
  have sub : insert y J ⊆ insert x (I ∪ insert y J) := Finset.subset_union_right.trans (Finset.subset_insert ..)
  have sub' : I ⊆ insert x (I ∪ insert y J) := Finset.subset_union_left.trans (Finset.subset_insert ..)
  have my := sub (Finset.mem_insert_self ..)
  rw [Finset.image_union,Finset.image_insert]
  refine ⟨_,_,_,rfl,d f (c.restrict (Finset.subset_union_left.trans (Finset.subset_insert ..))
    (Finset.insert_subset_insert _ Finset.subset_union_left)),?_,
    c.keep _ (Finset.mem_insert_self ..) _ (Finset.mem_insert_self ..) _ my e,
    r f (c.restrict (Finset.subset_union_right.trans (Finset.subset_insert ..)) sub)⟩
  intro w hw
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hw
  exact c.inc _ (sub' ht) _ my (l t ht)

theorem Record.edge (h : Record H q x S θ) (l : L k q) :
    ∀ t ∈ S, W.edge k x t := by
  obtain ⟨I,y,J,rfl,v,_,e,w⟩ := h
  exact Finset.forall_mem_union.mpr ⟨fun _ ht => H.edge v _ ht,
    (Finset.forall_mem_insert ..).mpr ⟨W.weaken e l,fun _ ht => W.trans (W.weaken e l) (w.2 _ ht)⟩⟩

theorem twice (v : H.ok x I) (iy : Below I y) (e : W.edge q x y) (w : Index W k y J θ)
    (l : L i q) (g : All W C (insert x (I ∪ insert y J))) (r : W.edge k y z) (b : Below J z) :
    ∃ t T, All W C (insert t T) ∧ W.edge i t x ∧ Below T x ∧ Record H q t T θ := by
  have h : Record H q x (I ∪ insert y J) θ := ⟨I,y,J,rfl,v,iy,e,w⟩
  obtain ⟨A,d⟩ := h.support
  have my : y ∈ insert x (I ∪ insert y J) := Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_insert_self ..))
  have bound : Below (insert x (I ∪ insert y J)) z := (Finset.forall_mem_insert ..).mpr
    ⟨(W.valid e).trans (W.valid r),Finset.forall_mem_union.mpr ⟨fun t ht => (iy _ ht).trans (W.valid r),
      (Finset.forall_mem_insert ..).mpr ⟨W.valid r,b⟩⟩⟩
  obtain ⟨f,c,p,m,_,fix⟩ := reflect_fixed r my g bound A
  have fx := fix _ (Finset.mem_insert_self ..) (W.valid e)
  have u := d f c
  rw [Finset.image_insert,fx] at p m
  rw [fx] at u
  obtain ⟨B,s⟩ := u.support
  obtain ⟨t,o,a',b',z'⟩ := reflect e (Finset.mem_insert_self ..) p m (insert i B)
  rw [Finset.image_insert] at a' b'
  exact ⟨_,_,a',z' _ (Finset.mem_insert_self ..) l,fun _ ht => b' _ (Finset.mem_insert_of_mem ht),
    s t (o.restrict (Finset.subset_insert ..) le_rfl)⟩

theorem Record.reduce (h : Record H q x S θ) (l : L i q) (g : All W C (insert x S))
    (β : Set.Iio θ) : ∃ v J, All W C (insert v J) ∧ W.edge i v x ∧ Below J x ∧ Record H q v J β.val := by
  obtain ⟨I,y,J,rfl,v,i,e,w⟩ := h
  simp only [All,Finset.forall_mem_insert,Finset.forall_mem_union] at g
  obtain ⟨z,_,u,T,p,b,t⟩ := w.1.step (C:=C.guard k y)
    (fun t ht => Fits.guard.mpr ⟨g.2.2.2 _ ht,w.2 t ht⟩) (Order.succ_lt_succ β.property)
  apply twice v i e (J:=T) ⟨t,fun _ ht => (Fits.guard.mp (p _ ht)).2⟩ l _ (Fits.guard.mp u).2 b
  simp only [All,Finset.forall_mem_insert,Finset.forall_mem_union]
  exact ⟨g.1,g.2.1,g.2.2.1,fun _ ht => (Fits.guard.mp (p _ ht)).1⟩

#print axioms twice


def Tag.push (H : Tag W k) (l : L k q) (a : Ordinal.{0}) : Tag W k where
  ok x S := Record H q x S a
  support h := h.support
  edge h := h.edge l

def Converts (H : Tag W k) (F : Seed) :=
  ∀ {x I S a}, H.ok x I → Strong W S (a + 1) →
    (∀ t ∈ S, W.edge k x t ∧ Below I t) → Strong W (insert x (I ∪ S)) (F.fn a)

def Realize (W : Static L ((· < ·) : X → X → Prop)) {k q : ℕ} (l : L k q) (G : Rule) :=
  ∀ {H : Tag W k} {F : Seed}, Converts H F → ∀ θ, Converts (H.push l θ) (level G F θ)

def ApplyRule (W : Static L ((· < ·) : X → X → Prop)) {k q : ℕ} (l : L k q) (G : Rule) :=
  ∀ {H : Tag W k} {F : Seed} {C : Env X} {x z : X} {I : Finset X} {θ a : Ordinal.{0}},
    Room W C k x z a → Record H q x I θ → W.edge k x z → All W C I →
    ∀ β : Set.Iio θ, Converts (H.push l β.val) F → Room W C k x z (G.act F a)

theorem basic_apply (l : L k q) : ApplyRule W l basic := by
  intro H F C x z I θ a h idx e b β f D g
  have r : All W D (insert x I) := (Finset.forall_mem_insert ..).mpr
    ⟨g.1,fun t ht => g.2 _ (b _ ht) (idx.edge l _ ht)⟩
  obtain ⟨v,J,p,vx,bj,u⟩ := idx.reduce l r β
  obtain ⟨S,d,bz,s⟩ := h _ (g.after vx bj)
  have w (t) (ht : t ∈ S) := Fits.more.mp (d t ht)
  have arg (t) (ht : t ∈ S) := And.intro (Fits.guard.mp (w t ht).1).2 (w t ht).2
  have all : All W D (insert v (J ∪ S)) := by
    rw [←Finset.insert_union]
    exact Finset.forall_mem_union.mpr ⟨p,fun t ht => (Fits.guard.mp (w _ ht).1).1⟩
  obtain ⟨A,dA,tA,sA⟩ := grow (W.trans vx e) (f u s arg) ((opow_pos _ omega0_pos).trans_le (F.large _))
    (Finset.forall_mem_union.mpr ⟨fun t ht => u.edge l _ ht,fun t ht => (arg _ ht).1⟩)
    (Finset.forall_mem_union.mpr ⟨fun t ht => (bj _ ht).trans (W.valid e),bz⟩) all
  exact ⟨A,dA,tA,sA.down (Order.lt_succ _).le⟩

theorem Room.foldRule {l : L k q} (act : ApplyRule W l G) (h : Room W C k x z a) (idx : Record H q x I θ)
    (e : W.edge k x z) (b : All W C I) (prev : ∀ β < θ, Converts (H.push l β) (level G F β)) (w : List (Set.Iio θ)) :
    Room W C k x z (w.foldr (lower G F θ) a) := by
  induction w with
  | nil => exact h
  | cons β w ih => exact act ih idx e b β (prev _ β.property)

set_option maxHeartbeats 800000 in
theorem realize {l : L k q} (act : ApplyRule W l G) : Realize W l G := by
  intro H F P θ
  induction θ using WellFoundedLT.induction with
  | ind θ prev =>
    intro x I S a idx s d
    change Record H q x I θ at idx
    by_cases p : θ = 0
    · rw [p,level_zero]
      obtain ⟨A,y,J,rfl,h,_,e,w⟩ := idx
      exact (P h s (fun t ht => ⟨(d _ ht).1, fun _ hr => (d _ ht).2 _ (Finset.mem_union_left _ hr)⟩)).mono
        (Finset.insert_subset_insert _ (Finset.union_subset_union Finset.subset_union_left le_rfl))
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
        refine Fits.more.mpr ⟨Fits.guard.mpr ⟨g _ (Finset.mem_image_of_mem _ (sD hu)),c.keep k (by simp) _ mx _ (sD hu) (d u hu).1⟩,?_⟩
        intro v hv0
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hv0
        exact c.inc _ (iD hv) _ (sD hu) ((d u hu).2 _ hv)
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
      obtain ⟨T,t',bt,sT⟩ := Room.foldRule act room idx' ez gi prev w C ⟨gx,fun _ h _ => h⟩
      exact ⟨z,⟨y,Finset.image_mono f sD hy,zy⟩,(Fits.guard.mp vz).1,T,t',bt,sT.down (hw.trans (Order.lt_succ _)).le⟩


def nextRule (G : Rule) : Rule where
  act := slope G
  norm := slope_normal G
  fixed F a h := by
    have p : 0 < a := (positive G F _ _).trans_eq h
    have e := level_fix G F (a:=0) p
    rw [level_zero] at e
    exact (congrArg F.fn h.symm).trans (e.trans h)

variable [IsWellOrder ℕ L]

theorem perform {v : X} {D : Env X} {l : L k q} (real : Realize W l G) (f : Converts H F)
    (h : Room W C k x z a) (e : W.edge k x z) (g : Extends W C D k x)
    (u : L q j) (xt : ∃ t, W.edge j x t)
    (w : H.ok v J) (p : All W D (insert v J)) (vx : W.edge q v x) (bj : Below J x) :
    ∃ A, All W D A ∧ Below A z ∧ Strong W A (slope G F a + 1) := by
  have m := _root_.trans l u
  obtain ⟨t,ht⟩ := xt
  obtain ⟨y,dy,yx⟩ := send ht m (Fits.more.mpr ⟨Fits.guard.mpr ⟨g.1,vx⟩,bj⟩)
  obtain ⟨dy',jy⟩ := Fits.more.mp dy
  obtain ⟨gy,vy⟩ := Fits.guard.mp dy'
  obtain ⟨T,d,bz,s⟩ := h _ (g.after yx (I:=∅) (by simp [Below]))
  have arg := fun t ht => Fits.guard.mp (Fits.more.mp (d t ht)).1
  have all : All W D (insert v (J ∪ insert y T)) := by
    rw [←Finset.insert_union]
    exact Finset.forall_mem_union.mpr ⟨p,(Finset.forall_mem_insert ..).mpr ⟨gy,fun _ ht => (arg _ ht).1⟩⟩
  obtain ⟨a',U,good,av,bu,idx'⟩ := twice w jy vy (J:=T) ⟨s,fun _ ht => (arg _ ht).2⟩ l all (W.trans yx e) bz
  have tail : ∀ t ∈ ({v} : Finset X), W.edge k a' t ∧ Below U t := by simpa using And.intro av bu
  have v0 : Strong W {v} (0+1) := by rw [zero_add];exact .one
  have out := real f _ idx' v0 tail
  have aU : All W D (insert a' (U ∪ {v})) := by
    rw [←Finset.insert_union];exact Finset.forall_mem_union.mpr ⟨good,by simpa [All] using p _ (Finset.mem_insert_self ..)⟩
  have vz := W.trans (W.weaken vx l) e
  obtain ⟨A,dA,tA,sA⟩ := grow (W.trans av vz) out (positive ..)
    (Finset.forall_mem_union.mpr ⟨idx'.edge l,by simpa⟩)
    (Finset.forall_mem_union.mpr ⟨fun t ht => (bu _ ht).trans (W.valid vz),by simpa [Below] using W.valid vz⟩) aU
  exact ⟨A,dA,tA,sA.down (Order.lt_succ _).le⟩

theorem next_apply {l : L k q} (u : L q j) (a : Realize W l G) :
    ApplyRule W (_root_.trans l u) (nextRule G) := by
  intro H F C x z I θ b h idx e w β f D g
  have r : All W D (insert x I) := (Finset.forall_mem_insert ..).mpr
    ⟨g.1,fun t ht => g.2 _ (w _ ht) (idx.edge (_root_.trans l u) _ ht)⟩
  obtain ⟨v,J,p,vx,bj,t⟩ := idx.reduce u r β
  apply perform a f h e g u _ t p vx bj
  obtain ⟨_,y,_,_,_,_,e,_⟩ := idx
  exact ⟨y,e⟩

#print axioms next_apply
def emptyTag (W : Static L ((· < ·) : X → X → Prop)) (k : ℕ) : Tag W k where
  ok _ I := I = ∅
  support := by intro x I h;subst I; exact ⟨∅,by simp⟩
  edge := by intro x I h;subst I;simp

omit [IsWellOrder ℕ L] in
theorem Pays.empty (p : Pays W k F) : Converts (emptyTag W k) F := by
  intro x I S a h s d
  change I = ∅ at h
  subst I
  rw [Finset.empty_union]
  exact p s (fun t ht => (d _ ht).1)

omit [IsWellOrder ℕ L] in
theorem slope_pos (F : Seed) (a : Ordinal.{0}) : 0 < deriv (slope G F) a :=
  (positive G F _ _).trans_eq (deriv_fp (slope_normal G F) a)

def climbSeed (G : Rule) (F : Seed) : Seed where
  fn := deriv (slope G F)
  norm := isNormal_deriv _
  large a := by
    let A := deriv (slope G F) a
    have h := deriv_fp (slope_normal G F) a
    have f := level_fix G F (a:=0) (slope_pos (G:=G) F a)
    have eq : (level G F 0).fn A = A :=
      (congrArg (level G F 0).fn h.symm).trans (f.trans h)
    exact ((isNormal_opow one_lt_omega0).monotone (isNormal_deriv _).strictMono.le_apply).trans_eq
      (base_fixed _ eq)


omit [IsWellOrder ℕ L] in
theorem slope_approx (F : Seed) (h : b < deriv (slope G F) a) :
    ∃ c n, b < (slope G F)^[n] c ∧ (c = 0 ∨ ∃ u < a, c = deriv (slope G F) u + 1) := by
  induction a using Ordinal.limitRecOn with
  | zero =>
    rw [deriv_zero_right,lt_nfp_iff] at h
    obtain ⟨n,hn⟩ := h;exact ⟨_,_,hn,.inl rfl⟩
  | add_one a _ =>
    rw [deriv_add_one,lt_nfp_iff] at h
    obtain ⟨n,hn⟩ := h;exact ⟨_,_,hn,.inr ⟨a,Order.lt_succ _,rfl⟩⟩
  | limit a ha ih =>
    rw [deriv_limit _ ha,Ordinal.lt_iSup_iff] at h
    obtain ⟨i,hi⟩ := h
    obtain ⟨c,n,hc,h'⟩ := ih _ i.property hi
    refine ⟨c,n,hc,h'.imp_right ?_⟩
    rintro ⟨u,hu,r⟩
    exact ⟨u,hu.trans i.property,r⟩

theorem Pays.climb (p : Pays W k F) {l : L k q} (real : Realize W l G) (u : L q j) : Pays W j (climbSeed G F) := by
  intro x S a s e
  change Strong W (insert x S) (deriv (slope G F) a)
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
    obtain ⟨a',n,hn,base⟩ := slope_approx F hb
    have start : ∃ r < a + 1, a' = 0 ∨ ∃ v < a, r = v + 1 ∧ a' = deriv (slope G F) v + 1 := by
      rcases base with h0|⟨r,hr,h0⟩
      · exact ⟨0,bot_le.trans_lt (Order.lt_succ a),.inl h0⟩
      exact ⟨r+1,Order.succ_lt_succ hr,.inr ⟨r,hr,rfl,h0⟩⟩
    obtain ⟨r,hr,b0⟩ := start
    obtain ⟨z,⟨y,hy,zy⟩,v,U,g',bz,sU⟩ := (d f (c.restrict (Finset.subset_insert ..)
      (Finset.subset_insert ..))).step good hr
    have ex := (Fits.guard.mp v).2
    have eu := fun t ht => (Fits.guard.mp (g' t ht)).2
    have supply : Room W C k (f x) z a' := by
      rcases b0 with h0|⟨i,hi,rfl,h0⟩
      · rw [h0];exact .start (W.weaken ex (_root_.trans l u))
      rw [h0]
      exact .succ (W.weaken ex (_root_.trans l u)) (ih i hi sU eu) (slope_pos ..) (fun t ht => W.weaken (eu _ ht) (_root_.trans l u)) bz (fun t ht => (Fits.guard.mp (g' t ht)).1)
    have it (m : ℕ) : Room W C k (f x) z ((Higher.slope G F)^[m] a') := by
      induction m with
      | zero => exact supply
      | succ m im =>
        rw [Function.iterate_succ_apply']
        intro D g
        obtain ⟨v,d,vx⟩ := send ex u g.1
        exact perform real p.empty im (W.weaken ex (_root_.trans l u)) g u ⟨_,ex⟩ (v:=v) (J:=∅)
          rfl (by simpa [All]) vx (by simp [Below])
    obtain ⟨A,o,t,w⟩ := it n C ⟨fx,fun _ h _ => h⟩
    exact ⟨z,⟨y,Finset.mem_insert_of_mem hy,zy⟩,(Fits.guard.mp v).1,A,o,t,
      w.down (hn.trans (Order.lt_succ _)).le⟩

def rule (n : ℕ) : Rule := nextRule^[n] basic

theorem realize_all (I : Beyond.Levels L) (n : ℕ) :
    ∃ l : L (I.i 2) (I.i (3+n)), Realize W l (rule n) := by
  induction n with
  | zero => exact ⟨I.lt 2,realize (basic_apply _)⟩
  | succ n ih =>
    obtain ⟨l,h⟩ := ih
    rw [rule,Function.iterate_succ_apply']
    exact ⟨_,realize (next_apply (I.lt _) h)⟩

def high (n : ℕ) := climbSeed (rule n) epsilon

theorem high_paid : Paid high := by
  intro X _ L _ W I n
  obtain ⟨l,h⟩ := realize_all (W:=W) I n
  exact ⟨_,Pays.climb (F:=epsilon) (pay_fn I 0) h (I.lt _)⟩

def heights (a : Ordinal.{0}) (n : ℕ) := nfp (slope (rule n) epsilon) (a+1)

theorem heights_lt (ha : a < type Before) : (⨆ n, heights a n) < type Before := by
  have h := (delta_add (ha.trans_eq native_delta) (one_lt_omega0.trans Tower.omega_lt)).trans_eq native_delta.symm
  refine lt_of_le_of_lt (Ordinal.iSup_le_iff.mpr ?_) (uniform_lt high_paid h)
  intro n
  exact (nfp_le_fp (slope_normal _ _).monotone (high n).norm.strictMono.le_apply
    (deriv_fp (slope_normal _ _) _).le).trans (Ordinal.le_iSup (fun i => (high i).fn (a+1)) n)

#print axioms heights_lt
end
end OrdinalBridge.TbmsLower.Higher
