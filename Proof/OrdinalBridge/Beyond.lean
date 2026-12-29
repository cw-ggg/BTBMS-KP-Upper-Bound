import OrdinalBridge.TbmsClosed

/-! A diagram can act as the index of a Veblen function at the next lower
level of static reflection. This bounds three explicit iBLP cuts, whose exact
ranks follow from the expansions of period-two rows with arbitrary tails. -/

set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Beyond
open Ordinal TBMS.PTO
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  (W : Static L ((· < ·) : X → X → Prop))

structure Levels (L : ℕ → ℕ → Prop) where
  i : ℕ → ℕ
  lt : ∀ k, L (i k) (i (k+1))

variable (I : Levels L)

def To (q : ℕ) (A : Finset X) (x : X) := ∀ t ∈ A, W.edge q t x

def Fit (k : ℕ) (C D : Finset X) (x : X) := To W (I.i k) C x ∧ To W (I.i (k+1)) D x

def Good (k : ℕ) (C D S : Finset X) := ∀ t ∈ S, Fit W I k C D t

/-- Each descent leaves the entire new diagram pointing to its cut at level k. -/
def Val (k : ℕ) (S : Finset X) (a : Ordinal.{0}) : Prop :=
  ∃ J : Finset ℕ, ∀ (f : X → X), Copy W J S f → ∀ C D, Good W I k C D (S.image f) →
    ∀ b < a, ∃ z : X, (∃ y ∈ S.image f, z ≤ y) ∧ Fit W I k C D z ∧
      ∃ T : Finset X, Good W I k C D T ∧ To W (I.i k) T z ∧ Val k T b
termination_by a

variable {W I} {k q : ℕ} {C D S T A : Finset X} {x y z : X} {a b θ : Ordinal.{0}}

theorem To.next (h : To W q S x) (e : W.edge q x y) : To W q S y :=
  fun t ht => W.trans (h t ht) e

theorem Fit.next (h : Fit W I k C D x) (e : W.edge (I.i (k+1)) x y) : Fit W I k C D y :=
  ⟨h.1.next (W.weaken e (I.lt k)),h.2.next e⟩

theorem Fit.low : Fit W I k (C ∪ S) D x ↔ Fit W I k C D x ∧ To W (I.i k) S x := by
  simp only [Fit,To,Finset.forall_mem_union];tauto

theorem Fit.high : Fit W I k C (D ∪ S) x ↔ Fit W I k C D x ∧ To W (I.i (k+1)) S x := by
  simp only [Fit,To,Finset.forall_mem_union];tauto

theorem Val.zero : Val W I k S 0 := by
  rw [Val];exact ⟨∅,fun _ _ _ _ _ _ h => (not_lt_of_ge bot_le h).elim⟩

theorem Val.one : Val W I k {x} 1 := by
  rw [Val]
  refine ⟨∅,fun f _ C D t b hb => ?_⟩
  have m : f x ∈ ({x} : Finset X).image f := by simp
  rw [Order.lt_one_iff] at hb
  subst b
  exact ⟨f x,⟨_,m,le_rfl⟩,t _ m,∅,by simp [Good],by simp [To],.zero⟩

theorem Val.down (h : Val W I k S a) (l : b ≤ a) : Val W I k S b := by
  rw [Val] at h ⊢
  obtain ⟨J,s⟩ := h
  exact ⟨J,fun f c C D t d hd => s f c C D t d (hd.trans_le l)⟩

theorem Val.support (h : Val W I k S a) :
    ∃ J, ∀ f, Copy W J S f → Val W I k (S.image f) a := by
  rw [Val] at h
  obtain ⟨J,s⟩ := h
  refine ⟨J,fun f c => ?_⟩
  rw [Val]
  refine ⟨J,fun g d => ?_⟩
  rw [Finset.image_image]
  have m := fun (x : X) (hx : x ∈ S) => Finset.mem_image_of_mem f hx
  exact s (g ∘ f) ⟨fun x hx y hy l => d.inc _ (m x hx) _ (m y hy) (c.inc _ hx _ hy l),
    fun i hi x hx y hy e => d.keep i hi _ (m x hx) _ (m y hy) (c.keep i hi _ hx _ hy e)⟩

theorem Val.step (s : Val W I k S a) (g : Good W I k C D S) (l : b < a) :
    ∃ z : X, (∃ y ∈ S, z ≤ y) ∧ Fit W I k C D z ∧
      ∃ T : Finset X, Good W I k C D T ∧ To W (I.i k) T z ∧ Val W I k T b := by
  rw [Val] at s
  obtain ⟨J,h⟩ := s
  have c : Copy W J S id := ⟨fun _ _ _ _ t => t,fun _ _ _ _ _ _ t => t⟩
  have v := h id c C D
  rw [Finset.image_id] at v
  exact v g b l

theorem Val.add (s : Val W I k S a) (t : Val W I k T b)
    (st : ∀ y ∈ T, To W (I.i k) S y) : Val W I k (S ∪ T) (a + b) := by
  induction b using WellFoundedLT.induction generalizing S T with
  | ind b ih =>
    obtain ⟨J,js⟩ := s.support
    obtain ⟨K,ks⟩ := t.support
    rw [Val]
    refine ⟨insert (I.i k) (J ∪ K),fun f c C D u d hd => ?_⟩
    have s' := js f (c.restrict (by intro i hi; simp [hi]) Finset.subset_union_left)
    have t' := ks f (c.restrict (by intro i hi; simp [hi]) Finset.subset_union_right)
    rw [Finset.image_union] at u ⊢
    simp only [Good,Finset.forall_mem_union] at u
    by_cases l : d < a
    · obtain ⟨z,⟨y,hy,zy⟩,v⟩ := s'.step u.1 l
      exact ⟨z,⟨y,Finset.mem_union_left _ hy,zy⟩,v⟩
    have eq := Ordinal.add_sub_cancel_of_le (le_of_not_gt l)
    have db := (add_lt_add_iff_left a).mp (eq.trans_lt hd)
    have good : Good W I k (C ∪ S.image f) D (T.image f) := by
      intro y hy
      refine Fit.low.mpr ⟨u.2 y hy,?_⟩
      intro x hx
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
      exact c.keep _ (Finset.mem_insert_self ..) _ (Finset.mem_union_left _ hr) _ (Finset.mem_union_right _ hq) (st q hq r hr)
    obtain ⟨z,⟨y,hy,zy⟩,v,U,gu,bu,su⟩ := t'.step good db
    obtain ⟨gz,bz⟩ := Fit.low.mp v
    refine ⟨z,⟨y,Finset.mem_union_right _ hy,zy⟩,gz,S.image f ∪ U,?_,?_,?_⟩
    · exact Finset.forall_mem_union.mpr ⟨u.1,fun x hx => (Fit.low.mp (gu x hx)).1⟩
    · exact Finset.forall_mem_union.mpr ⟨bz,bu⟩
    · rw [← eq]
      exact ih _ db s' su (fun x hx => (Fit.low.mp (gu x hx)).2)

theorem reindex {r : ℕ} (e : W.edge q x z) (m : x ∈ S) (g : Good W I k C D S)
    (b : To W r S z) (l : L r q) (J : Finset ℕ) :
    ∃ f, Copy W J S f ∧ Good W I k C D (S.image f) ∧ To W r (S.image f) x := by
  let B := C ∪ D ∪ S
  let E := B.orderIsoOfFin rfl
  let c : B := ⟨x,Finset.mem_union_right _ m⟩
  let F (i : Fin B.card) := (E i).val
  have rd (t : B) : F (E.symm t) = t.val := congrArg Subtype.val (E.apply_symm_apply t)
  have bef (t : X) (h : t ∈ C ∪ D) : t < x := by
    rcases Finset.mem_union.mp h with h|h
    · exact W.valid ((g _ m).1 _ h)
    exact W.valid ((g _ m).2 _ h)
  have bd (t : B) : t.val < z := by
    rcases Finset.mem_union.mp t.property with h|h
    · exact (bef _ h).trans (W.valid e)
    · exact W.valid (b _ h)
  let K := insert r (insert (I.i k) (insert (I.i (k+1)) J))
  obtain ⟨G,inc,small,fix,keep,top⟩ := W.reflect F (E.symm c) (θ:=q) (u:=z) K
    (fun _ _ l => E.strictMono l) (fun i => bd (E i)) (by rw [rd]; exact e)
  rw [rd] at top
  let f (t : X) := if h : t ∈ B then G (E.symm ⟨t,h⟩) else t
  have val (t : X) (h : t ∈ B) : f t = G (E.symm ⟨t,h⟩) := dif_pos h
  have copy : Copy W K B f := by
    constructor
    · intro t ht u hu l
      rw [val t ht,val u hu]
      exact inc _ _ (E.symm.strictMono (show (⟨t,ht⟩ : B) < ⟨u,hu⟩ from l))
    · intro i hi t ht u hu p
      rw [val t ht,val u hu]
      exact keep i hi _ _ (by rw [rd,rd]; exact p)
  have left : C ∪ D ⊆ B := Finset.subset_union_left
  have right : S ⊆ B := Finset.subset_union_right
  have fixed (t : X) (h : t ∈ C ∪ D) : f t = t := by
    rw [val t (left h)]
    exact (fix _ (E.symm.strictMono (show (⟨t,left h⟩ : B) < c from bef _ h))).trans (rd _)
  refine ⟨f,copy.restrict (by intro i hi; simp [K,hi]) right,?_,?_⟩
  · intro u hu
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
    constructor
    · intro w hw
      have a := Finset.mem_union_left D hw
      have p := copy.keep (I.i k) (by simp [K]) _ (left a) _ (right ht) ((g _ ht).1 _ hw)
      rwa [fixed w a] at p
    · intro w hw
      have a := Finset.mem_union_right C hw
      have p := copy.keep (I.i (k+1)) (by simp [K]) _ (left a) _ (right ht) ((g _ ht).2 _ hw)
      rwa [fixed w a] at p
  · intro u hu
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
    rw [val t (right ht)]
    exact top r (by simp [K]) l _ (by rw [rd]; exact b _ ht)

theorem Val.mono (s : Val W I k S a) (st : S ⊆ T) : Val W I k T a := by
  obtain ⟨J,d⟩ := s.support
  rw [Val]
  refine ⟨J,fun f c C D g b hb => ?_⟩
  have sub := Finset.image_mono f st
  obtain ⟨z,⟨y,hy,zy⟩,v⟩ := (d f (c.restrict le_rfl st)).step (C:=C) (D:=D) (fun t ht => g t (sub ht)) hb
  exact ⟨z,⟨y,sub hy,zy⟩,v⟩

theorem Val.many (s : Val W I k S a) (e : W.edge (I.i (k+1)) x z) (m : x ∈ S)
    (g : Good W I k C D S) (b : To W (I.i k) S z)
    (lo : ∀ t ∈ S, t = x ∨ W.edge (I.i k) x t) (n : ℕ) :
    ∃ T, Good W I k C D T ∧ To W (I.i k) T x ∧ Val W I k T (a * n) := by
  obtain ⟨J,d⟩ := s.support
  induction n with
  | zero => rw [Nat.cast_zero,mul_zero]; exact ⟨∅,by simp [Good],by simp [To],.zero⟩
  | succ n ih =>
    obtain ⟨T,v,l,u⟩ := ih
    have g' : Good W I k (C ∪ T) D S := by
      intro t ht
      refine Fit.low.mpr ⟨g _ ht,?_⟩
      rcases lo t ht with rfl|h
      · exact l
      exact l.next h
    obtain ⟨f,c,p,r⟩ := reindex e m g' b (I.lt k) J
    rw [Nat.cast_succ,mul_add_one]
    exact ⟨T ∪ S.image f,Finset.forall_mem_union.mpr ⟨v,fun y hy => (Fit.low.mp (p y hy)).1⟩,
      Finset.forall_mem_union.mpr ⟨l,r⟩,u.add (d f c) (fun y hy => (Fit.low.mp (p y hy)).2)⟩

theorem Val.power (s : Val W I k S a) (e : ∀ y ∈ S, W.edge (I.i (k+1)) x y) :
    Val W I k (insert x S) (ω ^ a) := by
  induction a using WellFoundedLT.induction generalizing S x with
  | ind a ih =>
    by_cases ha : a = 0
    · rw [ha,opow_zero];exact (Val.one (x:=x)).mono (by simp)
    obtain ⟨J,d⟩ := s.support
    rw [Val]
    refine ⟨insert (I.i (k+1)) J,fun f c C D g b hb => ?_⟩
    obtain ⟨r,hr,n,hn⟩ := (lt_omega0_opow ha).mp hb
    rw [Finset.image_insert] at g ⊢
    simp only [Good,Finset.forall_mem_insert] at g
    have good : Good W I k C (D ∪ {f x}) (S.image f) := by
      intro y hy
      refine Fit.high.mpr ⟨g.2 y hy,?_⟩
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
      simpa [To] using c.keep _ (Finset.mem_insert_self ..) _
          (Finset.mem_insert_self ..) _ (Finset.mem_insert_of_mem ht) (e t ht)
    obtain ⟨z,⟨y,hy,zy⟩,v,U,u,l,h⟩ := (d f (c.restrict (Finset.subset_insert ..)
      (Finset.subset_insert ..))).step good hr
    obtain ⟨gz,xz⟩ := Fit.high.mp v
    have edge := xz _ (Finset.mem_singleton_self _)
    have ux := fun t ht => (Fit.high.mp (u t ht)).2 _ (Finset.mem_singleton_self _)
    have H := ih r hr h ux
    have gg : Good W I k C D (insert (f x) U) :=
      (Finset.forall_mem_insert _ _ _).mpr ⟨g.1,fun t ht => (Fit.high.mp (u t ht)).1⟩
    have ed := W.weaken edge (I.lt k)
    obtain ⟨T,p,w,sT⟩ := H.many edge (Finset.mem_insert_self ..) gg
      ((Finset.forall_mem_insert _ _ _).mpr ⟨ed,l⟩) ((Finset.forall_mem_insert _ _ _).mpr
        ⟨.inl rfl,fun t ht => .inr (W.weaken (ux _ ht) (I.lt k))⟩) n
    exact ⟨z,⟨y,Finset.mem_insert_of_mem hy,zy⟩,gz,T,p,w.next ed,sT.down hn.le⟩

structure Guard (W : Static L ((· < ·) : X → X → Prop)) (I : Levels L)
    (k : ℕ) (x : X) (S : Finset X) (θ : Ordinal.{0}) : Prop where
  edge : ∀ t ∈ S, W.edge (I.i (k+2)) x t
  val : Val W I (k+1) S θ

theorem Guard.copy (h : Guard W I k x S θ)
    (J : Finset ℕ) (keep : ∀ f, Copy W J S f → Val W I (k+1) (S.image f) θ)
    {f : X → X} (c : Copy W (insert (I.i (k+2)) J) (insert x S) f) :
    Guard W I k (f x) (S.image f) θ := by
  refine ⟨?_,keep f (c.restrict (Finset.subset_insert ..) (Finset.subset_insert ..))⟩
  intro t ht
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ht
  exact c.keep _ (Finset.mem_insert_self ..) _ (Finset.mem_insert_self ..) _ (Finset.mem_insert_of_mem hr) (h.edge _ hr)

/-- Turn a smaller index into a whole new guard pointing to the old first point. -/
theorem Guard.earlier (h : Guard W I k x S θ) (f : Fit W I k C D x) (l : b < θ) :
    ∃ u U, Guard W I k u U b ∧ Good W I k C D (insert u U) ∧ To W (I.i (k+1)) (insert u U) x := by
  have good : Good W I (k+1) ∅ {x} S := by
    intro t ht; simp [Fit,To,h.edge _ ht]
  obtain ⟨z,_,g,T,p,r,t⟩ := h.val.step good l
  have e := g.2 _ (Finset.mem_singleton_self _)
  have a : Guard W I k x T b := ⟨fun u hu => (p u hu).2 _ (Finset.mem_singleton_self _),t⟩
  obtain ⟨J,d⟩ := t.support
  have G : Good W I k C D (insert x T) := (Finset.forall_mem_insert ..).mpr
    ⟨f,fun u hu => f.next (W.weaken (a.edge _ hu) (I.lt (k+1)))⟩
  have bnd : To W (I.i (k+1)) (insert x T) z := (Finset.forall_mem_insert ..).mpr
    ⟨W.weaken e (I.lt (k+1)),r⟩
  obtain ⟨v,c,g',b'⟩ := reindex e (Finset.mem_insert_self ..) G bnd (I.lt (k+1)) (insert (I.i (k+2)) J)
  rw [Finset.image_insert] at g' b'
  exact ⟨_,_,a.copy J d c,g',b'⟩

variable (W I k) in
def Boost (θ : Ordinal.{0}) := ∀ {x S T a}, Guard W I k x S θ → Val W I k T (a+1) →
    (∀ t ∈ T, To W (I.i (k+1)) (insert x S) t) → Val W I k (insert x S ∪ T) (phi θ a)

variable (W I k x z) in
def Stock (a : Ordinal.{0}) := ∀ C D, Fit W I k C D x →
  ∃ T, Good W I k C D T ∧ To W (I.i k) T z ∧ Val W I k T (a+1)

theorem Guard.grow (h : Guard W I k x S θ) (e : To W (I.i (k+1)) (insert x S) z)
    (l : ∀ t ∈ T, To W (I.i (k+1)) (insert x S) t) (r : To W (I.i k) T z)
    (v : Val W I k (insert x S ∪ T) a) (o : 0 < a) (f : Fit W I k C D x) :
    ∃ A, Good W I k C D A ∧ To W (I.i k) A z ∧ Val W I k A (a+1+1) := by
  have b : To W (I.i k) (insert x S ∪ T) z := Finset.forall_mem_union.mpr
    ⟨fun t ht => W.weaken (e _ ht) (I.lt k),r⟩
  have p : ∀ t ∈ insert x S ∪ T, t = x ∨ W.edge (I.i (k+1)) x t :=
    Finset.forall_mem_union.mpr ⟨(Finset.forall_mem_insert ..).mpr
      ⟨.inl rfl,fun t ht => .inr (W.weaken (h.edge t ht) (I.lt _))⟩,
      fun t ht => .inr (l t ht _ (Finset.mem_insert_self ..))⟩
  have g : Good W I k C D (insert x S ∪ T) := by
    intro t ht;rcases p t ht with rfl|u
    · exact f
    exact f.next u
  have ez := e x (Finset.mem_insert_self ..)
  obtain ⟨U,u,j,d⟩ := v.many ez (Finset.mem_union_left _ (Finset.mem_insert_self ..)) g b
    (fun t ht => (p t ht).imp_right fun w => W.weaken w (I.lt k)) 2
  have ed := W.weaken ez (I.lt k)
  have m : a+1 ≤ a * ((2 : ℕ) : Ordinal.{0}) := by
    rw [Nat.cast_succ,mul_add_one,Nat.cast_one,mul_one];exact (add_le_add_iff_left a).mpr (Order.one_le_iff_pos.mpr o)
  exact ⟨U ∪ {x},Finset.forall_mem_union.mpr ⟨u,by simpa⟩,
    Finset.forall_mem_union.mpr ⟨j.next ed,by simpa⟩,(d.down m).add .one (by simpa)⟩

theorem Stock.apply {β : Set.Iio θ} (s : Stock W I k x z a) (h : Guard W I k x S θ)
    (e : W.edge (I.i (k+1)) x z) (v : Boost W I k β.val) : Stock W I k x z (lower θ β a) := by
  intro C D f
  obtain ⟨u,U,w,d,r⟩ := h.earlier f β.property
  obtain ⟨T,p,b,t⟩ := s C (D ∪ insert u U) (Fit.high.mpr ⟨f,r⟩)
  have m := fun y hy => (Fit.high.mp (p y hy)).2
  obtain ⟨A,g,j,a'⟩ := w.grow (r.next e) m b (v w t m) (phi_positive _ _) (d _ (Finset.mem_insert_self ..))
  exact ⟨A,g,j,a'.down (Order.lt_succ _).le⟩

theorem Stock.fold (s : Stock W I k x z a) (h : Guard W I k x S θ)
    (e : W.edge (I.i (k+1)) x z) (v : ∀ β < θ, Boost W I k β) (w : List (Set.Iio θ)) :
    Stock W I k x z (w.foldr (lower θ) a) := by
  induction w with
  | nil => exact s
  | cons β w ih => exact ih.apply h e (v _ β.property)

/-- The Veblen index itself is represented by a finite diagram, one level up. -/
theorem boost (W : Static L ((· < ·) : X → X → Prop)) (I : Levels L) (k : ℕ) (θ : Ordinal.{0}) :
    Boost W I k θ := by
  induction θ using WellFoundedLT.induction with
  | ind θ prev =>
    intro x S T a h t e
    by_cases p : θ = 0
    · rw [phi,if_pos p]
      apply ((t.down (Order.lt_succ a).le).power (x:=x) (fun y hy => e y hy _ (Finset.mem_insert_self ..))).mono
      intro y hy; simp at hy ⊢;tauto
    induction a using WellFoundedLT.induction generalizing x S T with
    | ind a ih =>
      obtain ⟨J,d⟩ := h.val.support
      obtain ⟨K,r⟩ := t.support
      rw [Val]
      refine ⟨insert (I.i (k+1)) (insert (I.i (k+2)) J ∪ K),fun f c C D g b hb => ?_⟩
      have h' := h.copy J d (c.restrict (Finset.subset_union_left.trans (Finset.subset_insert ..)) Finset.subset_union_left)
      have t' := r f (c.restrict (Finset.subset_union_right.trans (Finset.subset_insert ..)) Finset.subset_union_right)
      rw [Finset.image_union,Finset.image_insert] at g ⊢
      have m : f x ∈ insert (f x) (S.image f) := Finset.mem_insert_self ..
      have fx := g _ (Finset.mem_union_left _ m)
      have good : Good W I k C (D ∪ insert (f x) (S.image f)) (T.image f) := by
        intro y hy
        refine Fit.high.mpr ⟨g y (Finset.mem_union_right _ hy),?_⟩
        rw [←Finset.image_insert]
        intro z hz
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
        exact c.keep _ (Finset.mem_insert_self ..) _ (Finset.mem_union_left _ hw) _
          (Finset.mem_union_right _ hv) (e _ hv _ hw)
      obtain ⟨a',w,hw,base⟩ := phi_approx p hb
      have start : ∃ u < a + 1, a' = 0 ∨ ∃ v < a, u = v + 1 ∧ a' = phi θ v + 1 := by
        rcases base with h0|⟨u,hu,h0⟩
        · exact ⟨0,bot_le.trans_lt (Order.lt_succ a),.inl h0⟩
        exact ⟨u+1,Order.succ_lt_succ hu,.inr ⟨u,hu,rfl,h0⟩⟩
      obtain ⟨u,hu,b0⟩ := start
      obtain ⟨z,⟨y,hy,zy⟩,v,U,g',bz,sU⟩ := t'.step good hu
      obtain ⟨vz,ez⟩ := Fit.high.mp v
      have ex := ez _ m
      have eu := fun s hs => (Fit.high.mp (g' s hs)).2
      have supply : Stock W I k (f x) z a' := by
        rcases b0 with h0|⟨j,hj,rfl,h0⟩
        · rw [h0];intro C' D' u'
          exact ⟨{f x},by simpa [Good],by simpa [To] using W.weaken ex (I.lt k),by rw [zero_add];exact .one⟩
        rw [h0]
        exact fun _ _ f' => h'.grow ez eu bz (ih j hj h' sU eu) (phi_positive ..) f'
      obtain ⟨A,q,o,u'⟩ := supply.fold h' ex prev w C D fx
      exact ⟨z,⟨y,Finset.mem_union_right _ hy,zy⟩,vz,A,q,o,u'.down (hw.trans (Order.lt_succ _)).le⟩

theorem Val.bound [WellFoundedLT X] (s : Val W I k S a)
    (u : ∀ y ∈ S, typein ((· < ·) : X → X → Prop) y < b) : a ≤ b := by
  induction a using WellFoundedLT.induction generalizing S b with
  | ind a ih =>
    apply le_of_forall_lt
    intro d hd
    obtain ⟨z,⟨y,hy,zy⟩,_,T,_,v,sT⟩ := s.step (C:=∅) (D:=∅) (by simp [Good,Fit,To]) hd
    let r := ((· < ·) : X → X → Prop)
    have l : typein r z ≤ typein r y := by
      rcases zy.eq_or_lt with h|h
      · exact le_of_eq (congrArg (typein r) h)
      exact ((typein_lt_typein r).mpr h).le
    exact (ih d hd sT (fun x hx => (typein_lt_typein r).mpr (W.valid (v _ hx)))).trans_lt
      (l.trans_lt (u _ hy))

variable (W I q) in
def Can (a : Ordinal.{0}) := ∀ (k : ℕ) {x y}, W.edge q x y → Val W I k {x,y} a

theorem supplyPair {r : ℕ} (e : W.edge q x y) (l : L r q) (g : Fit W I k C D x) :
    ∃ u v, Fit W I k C D u ∧ W.edge r u v ∧ W.edge r v x := by
  obtain ⟨f,_,d,p⟩ := reindex e (Finset.mem_singleton_self x) (C:=C) (D:=D) (I:=I) (k:=k)
    (by simpa [Good]) (by simpa [To] using W.weaken e l) l ∅
  have m : f x ∈ ({x} : Finset X).image f := by simp
  obtain ⟨v,uv,vx⟩ := TbmsLower.split e l (p _ m)
  exact ⟨f x,v,d _ m,uv,vx⟩

variable [IsWellOrder ℕ L]

theorem can_height {c0 : Ordinal.{0}} (small : ∀ n, typein L (I.i n) < c0) (ha : c0+a ≤ typein L q) : Can W I q a := by
  induction a using WellFoundedLT.induction generalizing q with
  | ind a ih =>
    intro k x y e
    rw [Val]
    refine ⟨{q},fun f c C D g b hb => ?_⟩
    have lt := ((add_lt_add_iff_left (c0 : Ordinal.{0})).mpr hb).trans_le ha
    obtain ⟨r,hr⟩ := typein_surj L (lt.trans (typein_lt_type _ _))
    have rq := (typein_lt_typein L).mp (hr.trans_lt lt)
    have e' := c.keep q (by simp) x (by simp) y (by simp) e
    have m : f x ∈ ({x,y} : Finset X).image f := by simp
    obtain ⟨u,v,p,uv,vx⟩ := supplyPair e' rq (g _ m)
    have kr (n) := (typein_lt_typein L).mp ((small n).trans_le (le_self_add.trans hr.ge))
    exact ⟨f x,⟨_,m,le_rfl⟩,g _ m,{u,v},by simp [Good,p,p.next (W.weaken uv (kr _))],
      by simp [To,W.weaken vx (kr k),W.weaken (W.trans uv vx) (kr k)],ih b hb hr.ge k uv⟩

omit [IsWellOrder ℕ L] in
theorem Can.diag {r : ℕ} (h : Can W I r a) (lo : ∀ n, L (I.i n) r) (l : L r q) :
    Can W I q (phi a 0) := by
  intro k x y e
  rw [Val]
  refine ⟨{q},fun f c C D g b hb => ?_⟩
  have e' := c.keep q (by simp) x (by simp) y (by simp) e
  have m : f x ∈ ({x,y} : Finset X).image f := by simp
  obtain ⟨u,v,p,uv,vx⟩ := supplyPair e' l (g _ m)
  obtain ⟨w,vw,wx⟩ := TbmsLower.split e' l vx
  obtain ⟨t,wt,tx⟩ := TbmsLower.split e' l wx
  have uw := W.trans uv vw
  have ut := W.trans uw wt
  have H : Guard W I k u {v,w} a :=
    ⟨by simp [W.weaken uv (lo (k+2)),W.weaken uw (lo (k+2))],h _ vw⟩
  have V : Val W I k (insert u {v,w} ∪ {t}) (phi a 0) := by
    apply boost W I k a H
    · rw [zero_add];exact .one
    simp [To,W.weaken ut (lo (k+1)),W.weaken (W.trans vw wt) (lo (k+1)),W.weaken wt (lo (k+1))]
  refine ⟨f x,⟨_,m,le_rfl⟩,g _ m,_,?_,?_,V.down hb.le⟩
  · simp [Good,p,p.next (W.weaken uv (lo _)),p.next (W.weaken uw (lo _)),p.next (W.weaken ut (lo _))]
  simp [To,W.weaken (W.trans uv vx) (lo k),W.weaken vx (lo k),W.weaken wx (lo k),W.weaken tx (lo k)]

end
end OrdinalBridge.TbmsLower.Beyond
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Beyond
open Ordinal TBMS.PTO
open scoped Ordinal
noncomputable section
variable {a b θ : Ordinal.{0}}

def stage (a : Ordinal.{0}) : ℕ → Ordinal.{0}
  | 0 => a+1
  | n+1 => phi (stage a n) 0

def gamma (a : Ordinal.{0}) := ⨆ n, stage a n

theorem static_gamma {X : Type} {R : X → X → Prop} [w : IsWellOrder X R]
    {L : ℕ → ℕ → Prop} [IsWellOrder ℕ L] (W : Static L R)
    (ha : ω+(a+1)+ω < type L) : gamma a ≤ type R := by
  letI o := IsWellOrder.linearOrder R
  letI wf : WellFoundedLT X := ⟨w.wf⟩
  let b := ω+(a+1)
  have ob : ω ≤ b := le_self_add
  have small (n : ℕ) : (n : Ordinal.{0}) < type L :=
    (natCast_lt_omega0 n).trans_le (ob.trans (le_self_add.trans ha.le))
  choose i hi using fun n => typein_surj L (small n)
  let I : Levels L := ⟨i,fun n => (typein_lt_typein L).mp (by rw [hi,hi];simp)⟩
  have base (n : ℕ) : b+n < type L := ((add_lt_add_iff_left b).mpr (natCast_lt_omega0 n)).trans ha
  choose q hq using fun n => typein_surj L (base n)
  have can (n : ℕ) : Can W I (q n) (stage a n) := by
    induction n with
    | zero =>
      apply can_height (c0:=ω)
      · intro m; change typein L (i m) < ω;rw [hi];exact natCast_lt_omega0 m
      rw [hq,Nat.cast_zero,add_zero,stage]
    | succ n ih =>
      apply ih.diag
      · intro m
        apply (typein_lt_typein L).mp
        change typein L (i m) < _
        rw [hi,hq];exact (natCast_lt_omega0 _).trans_le (ob.trans le_self_add)
      apply (typein_lt_typein L).mp
      rw [hq,hq];exact (add_lt_add_iff_left b).mpr (by simp)
  exact Ordinal.iSup_le_iff.mpr fun n => (can n 0 (W.initial _)).bound (fun _ _ => typein_lt_type R _)

theorem gamma_lt (ha : a < type Before) : gamma a < type Before := by
  have l := delta_add (delta_add Tower.omega_lt (delta_add (ha.trans_eq native_delta)
    (one_lt_omega0.trans Tower.omega_lt))) Tower.omega_lt
  obtain ⟨n,hn⟩ := Tower.exists_gt l
  letI : IsWellOrder ℕ (Fair.Lt (Tower.rel n)) := Tower.wo (n+1)
  exact ((static_gamma (Fair.witness (Tower.rel n)) hn).trans_lt (Tower.below (n+1))).trans_eq native_delta.symm

theorem gamma_base (a : Ordinal.{0}) : a < gamma a :=
  (Order.lt_succ a).trans_le (Ordinal.le_iSup (stage a) 0)

theorem gamma_phi (l : θ < gamma a) : phi θ (gamma a) = gamma a := by
  obtain ⟨m,hm⟩ := Ordinal.lt_iSup_iff.mp l
  have mono : Monotone (stage a) := monotone_nat_of_le_succ fun n => diagonal_strict.le_apply
  refine le_antisymm ?_ (phi_normal _).strictMono.le_apply
  rw [gamma,(phi_normal θ).map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le_iff.mpr
  intro n
  have jm := hm.trans_le (mono (Nat.le_max_left m n))
  have jn := mono (show n ≤ max m n + 1 by omega)
  exact ((phi_normal _).monotone jn).trans ((phi_fp (a:=0) jm).le.trans (Ordinal.le_iSup (stage a) (max m n + 1)))

theorem gamma_closed (l : θ < gamma a) (u : b < gamma a) : phi θ b < gamma a :=
  ((phi_normal _).strictMono u).trans_eq (gamma_phi l)

#print axioms gamma_lt
#print axioms gamma_phi
end
end OrdinalBridge.TbmsLower.Beyond
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Beyond
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open scoped Ordinal
noncomputable section

/-- A period-two row followed by an arbitrary tail rooted at that row. -/
def seat (h u : ℕ) (Y : Diagram) : Diagram :=
  [⟨2,[0,1,h,u+1],[]⟩] ++ Y.map (pushLine fun t => u+1+t)

def block (V : Diagram) (P : List Diagram) : Diagram :=
  P.foldl (fun U Y => U ++ seat (V.length+1) (V.length+U.length) Y) (Ladder.block V 0)

theorem snoc (V : Diagram) (P : List Diagram) (Y : Diagram) :
    block V (P++[Y]) = block V P ++ seat (V.length+1) (V.length+(block V P).length) Y := by
  rw [block,List.foldl_append];rfl

theorem len (V X : Diagram) (P : List Diagram) : (block X P).length = (block V P).length := by
  induction P using List.reverseRecOn with
  | nil => rfl
  | append_singleton P Y ih => simp [snoc,seat,ih]

theorem ne (V : Diagram) (P : List Diagram) : block V P ≠ [] := by
  cases P using List.reverseRecOn with
  | nil => exact Ladder.ne V 0
  | append_singleton P Y => simp [snoc,seat]

variable {V X Y : Diagram} {m : List Diagram} {a : Ordinal.{0}}

theorem slide_seat {c u : ℕ} (l : 1 < c) (j : c ≤ u+1) (h L i : ℕ) (Y : Diagram) :
    (seat h u Y).map (pushLine (slide c L i)) = seat (slide c L i h) (u+i*L) Y := by
  have lo : slide c L i 0 = 0 := if_pos (by omega)
  have one : slide c L i 1 = 1 := if_pos l
  have endp : slide c L i (u+1) = u+i*L+1 := by rw [slide,if_neg (by omega)];omega
  have f : slide c L i ∘ (fun t => u+1+t) = fun t => u+i*L+1+t := by
    funext t; rw [Function.comp_apply,slide,if_neg (by omega)];omega
  simp only [seat,List.map_append,List.map_cons,List.map_nil,List.map_map]
  congr 1
  · simp [pushLine,lo,one,endp]
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply,pushLine,List.map_map,f]

theorem move (v : 0 < V.length) (L i : ℕ) (eq : X.length = V.length+i*L) :
    (block V m).map (pushLine (slide (V.length+1) L i)) = block X m := by
  induction m using List.reverseRecOn with
  | nil => exact Ladder.move (m:=0) v L i eq
  | append_singleton m Y ih =>
    rw [snoc,List.map_append,ih,snoc,slide_seat (by omega) (by omega)]
    rw [len V X,eq,slide,if_neg (by omega)]
    congr 2 <;> omega

structure Brick where
  part : Diagram → Diagram
  nz : ∀ V, part V ≠ []
  size : ∀ V X, (part X).length = (part V).length
  shift : ∀ {V X : Diagram}, 0 < V.length → ∀ L i, X.length = V.length+i*L →
    (part V).map (pushLine (slide (V.length+1) L i)) = part X

def asBrick (P : List Diagram) : Brick :=
  ⟨fun V => block V P,fun V => ne V P,fun V X => len V X P,move⟩

def cap (V : Diagram) (m : Brick) : Diagram :=
  (V ++ m.part V) ++ [⟨2,[0,1,V.length+1,(V ++ m.part V).length+1],[]⟩]

section
variable {m : Brick}
def anchor (V : Diagram) (m : Brick) (r : Rows (V ++ m.part V)) :=
  socket V (m.part V) r (m.nz V)

def decor (V : Diagram) (m : Brick) (Y : Diagram) := V ++ m.part V ++
  Y.map (pushLine fun x => if x = 0 then V.length+1 else V.length+(m.part V).length+x)

theorem decor_join (r : Rows (V ++ m.part V)) (Y : Diagram) :
    decor V m Y = (anchor V m r).join Y := by
  have e : (anchor V m r).addr = fun x => if x = 0 then V.length+1
      else V.length+(m.part V).length+x := by
    funext x
    by_cases z : x = 0
    · subst x; rfl
    rw [Link.pos _ (Nat.pos_of_ne_zero z),if_neg z]
    simp [anchor,socket]
  rw [Link.join,Link.ren,e];rfl

theorem decor_pos (r : Rows (V ++ m.part V)) (p : Path IBLP.D Y) (ny : Y ≠ []) :
    0 < (active (decor V m Y)).pivot := by
  rw [decor_join r,Link.pivot_join _ (sound030.ofPath p) ny]
  cases (active Y).pivot with
  | zero => exact Nat.zero_lt_succ _
  | succ n => rw [Link.succ];omega

/-- A copy attached to a finished block starts another block after all
the preceding copies, with the same relative labels. -/
theorem copies_next (v : 0 < V.length) (r : Rows (V ++ m.part V)) (Y : Diagram) (i : ℕ) :
    let W := m.part V ++ Y.map (anchor V m r).ren
    series V W (i+1) = decor (series V W i) m Y := by
  dsimp only
  rw [series,anchor,lifted_tile r (m.nz V) Y i]
  let W := m.part V ++ Y.map (anchor V m r).ren
  have e : (series V W i).length = V.length + i*((m.part V).length+Y.length) := by
    rw [series_len]; simp [W]
  rw [m.shift v _ _ e,←List.append_assoc,decor]
  have aux : ((fun x => if x = 0 then V.length+1+i*((m.part V).length+Y.length)
      else V.length+(m.part V).length+i*((m.part V).length+Y.length)+x) : ℕ → ℕ) =
      (fun x => if x = 0 then (series V W i).length+1
      else (series V W i).length+(m.part (series V W i)).length+x) := by
    funext x
    rw [e,m.size V (series V W i)]
    split <;> omega
  rw [aux]
  rfl

def Bounded (m : Brick) (F : Ordinal.{0} → Ordinal.{0}) :=
  ∀ {V : Diagram} {a : Ordinal.{0}}, 0 < V.length → Path IBLP.D (V ++ m.part V) →
    R V ≤ F a → R (V ++ m.part V) ≤ F (a+1)

/-- The rank contributed by a tail of rank `d` is at most `ω ^ d`
additional indices in the normal function for this block. -/
theorem bound_decor {F : Ordinal.{0} → Ordinal.{0}} (f : Order.IsNormal F)
    (b : Bounded m F) (v : 0 < V.length) (p : Path IBLP.D Y)
    (u : Path IBLP.D (decor V m Y)) (h : R V ≤ F a) : R (decor V m Y) ≤ F (a+ω ^ R Y) := by
  induction sy : R Y using WellFoundedLT.induction generalizing V Y a with
  | ind d ih =>
    have q : Path IBLP.D (V ++ m.part V) := u.trans (Path.append _ _)
    have r := (sound030.ofPath q).rows
    by_cases ny : Y = []
    · subst Y
      rw [←sy,rank_empty,opow_zero,decor,List.map_nil,List.append_nil]
      exact b v q h
    have sound := sound030.ofPath p
    have small (i) := (step_lt sound (Y:=op Y i) ⟨ny,i,rfl⟩).trans_eq sy
    rw [expand_lim (sound030.ofPath u) (decor_pos r p ny)]
    apply Ordinal.iSup_le_iff.mpr
    intro n
    have pn := u.next (n+2) ((sound030.ofPath u).always _)
    rw [decor_join r] at u pn ⊢
    by_cases cut : (active Y).pivot = 0
    · let W := m.part V ++ Y.dropLast.map (anchor V m r).ren
      have e : op ((anchor V m r).join Y) (n+2) = series V W (n+2) :=
        flat_cases r (m.nz V) p ny cut u n
      rw [e] at pn ⊢
      have aux (i : ℕ) (t : Path IBLP.D (series V W i)) :
          R (series V W i) ≤ F (a+ω ^ R Y.dropLast * i) := by
        induction i with
        | zero => simpa [series]
        | succ i hi =>
          have g : Path IBLP.D (series V W i) := t.trans (Path.append _ _)
          rw [show series V W (i+1) = decor (series V W i) m Y.dropLast from
            copies_next v r Y.dropLast i] at t ⊢
          rw [Nat.cast_succ,mul_add_one,←add_assoc]
          exact ih _ (small 0) (by rw [series_len];omega) (p.next _ (sound.always 0)) t (hi g) rfl
      exact (aux _ pn).trans (f.strictMono ((add_lt_add_iff_left a).mpr
        (opow_mul_lt_opow (natCast_lt_omega0 _) (small 0)))).le
    rw [pos_tail _ p (Nat.pos_of_ne_zero cut),←decor_join r] at pn ⊢
    exact (ih _ (small _) v (p.next _ (sound.always _)) pn h rfl).trans
      (f.strictMono ((add_lt_add_iff_left a).mpr ((isNormal_opow one_lt_omega0).strictMono (small _)))).le

theorem pivot (V : Diagram) (m : Brick) : (active (cap V m)).pivot = 1 := by
  rw [cap,lastLine];rfl

theorem repeat_op {T : Diagram} (s : Link) (p : Path IBLP.D T) (drop : T.dropLast = s.first)
    (cut : (active T).pivot = 1) (ctrl : (active T).ap T.length = s.addr) (i : ℕ) :
    op T (i+2) = s.rep (i+2) := by
  have cp : copy T = s.join T := by
    rw [copy,cut,Nat.sub_self,List.drop_zero,drop,Link.join]
    apply congrArg (s.first ++ ·)
    apply List.map_congr_left
    intro t _
    have ok (b : ℕ) : survives T (active T) t b = true := by
      rw [survives,cut,List.find?_eq_none.mpr (by
        intro x h
        have : 0 < x := Nat.lt_of_le_of_lt (Nat.zero_le _) (chase_pos h)
        simp;omega)]
    change transfer T (active T) t = _
    rw [transfer,List.filter_eq_self.mpr (fun _ _ => ok _),ctrl];rfl

  have b := bare_of (sound030.ofPath p) (by rw [cut];decide)
  have rep (n) : (copies T n).dropLast = s.rep (n+1) := by
    induction n with
    | zero =>
      change T.dropLast = s.join []
      rw [s.join_empty]; exact drop
    | succ n ih =>
      have nz := List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) (b.all n).room)
      rw [Link.copies_tail,cp,
        s.copies_eq b,s.drop nz,ih,s.rep_next (n+1)]
  have d : s.first ++ (s.rep (i+2)).drop s.first.length = s.rep (i+2) :=
    List.prefix_iff_eq_append.mp (List.prefix_append _ _)
  have h : Path IBLP.D s.first := by
    rw [←drop];exact p.next 0 ((sound030.ofPath p).always _)
  have c := s.rep_rows (clean h) (i+2)
  have l : T.length-1 = s.first.length := by rw [←List.length_dropLast,drop]
  change op T (i+2) = _
  rw [expand_op (by rw [cut];decide),expand,rep,l,show T.dropLast = s.first from drop]
  rw [dry (by rw [d];exact c.2) (by rw [d];exact c.1),d]

theorem block_op (p : Path IBLP.D (cap V m)) (r : Rows (V ++ m.part V)) (i : ℕ) :
    op (cap V m) (i+2) = (anchor V m r).rep (i+2) := by
  apply repeat_op _ p _ (pivot V m)
  · funext i
    rw [cap,lastLine]
    cases i with
    | zero => rfl
    | succ i =>
      rw [Link.succ]
      change _ = (V ++ m.part V).length+(i+1)
      simp [Line.ap,Line.minPt,Line.pivot,Line.atN,Line.count];omega
  rw [cap];exact List.dropLast_concat

/-- One more period-two row is bounded by any common fixed point above the
base for the preceding bound and for exponentiation. -/
theorem bound_next {F : Ordinal.{0} → Ordinal.{0}} (f : Order.IsNormal F)
    (b : Bounded m F) (v : 0 < V.length) (p : Path IBLP.D (cap V m))
    (h : R V < a) (fix : F a = a) (pow : ω ^ a = a) : R (cap V m) ≤ a := by
  have add := isPrincipal_add_omega0_opow a
  rw [pow] at add
  have q := p
  rw [cap] at q
  have g : Path IBLP.D (V ++ m.part V) := q.trans (Path.append _ _)
  have r := (sound030.ofPath g).rows
  let s := anchor V m r
  have path (n : ℕ) : Path IBLP.D (s.rep n) := by
    match n with
    | 0 => exact Path.ofPrefix List.nil_prefix
    | 1 => rw [s.rep_next,show s.rep 0 = [] from rfl,s.join_empty];exact g
    | n+2 =>
      rw [←block_op p r]
      exact p.next _ ((sound030.ofPath p).always _)
  have bound (n : ℕ) : R (s.rep n) < a := by
    induction n with
    | zero => change R [] < a; simp; exact bot_le.trans_lt h
    | succ n ih =>
      have e : s.rep (n+1) = decor V m (s.rep n) := (decor_join r _).symm
      rw [e]
      have u : Path IBLP.D (decor V m (s.rep n)) := e ▸ path (n+1)
      have l := ((isNormal_opow one_lt_omega0).strictMono ih).trans_eq pow
      exact (bound_decor f b v (path n) u (a:=R V) f.strictMono.le_apply).trans_lt
        ((f.strictMono (add h l)).trans_eq fix)
  rw [expand_lim (sound030.ofPath p) (by rw [pivot];decide)]
  exact Ordinal.iSup_le_iff.mpr fun n => (congrArg IBLP.Shift.R (block_op p r n)).trans_le (bound (n+2)).le


def Starts (m : Brick) (F : Ordinal.{0} → Ordinal.{0}) :=
  ∀ {V : Diagram}, 0 < V.length → Path IBLP.D (V ++ m.part V) →
    ∃ d, R V < F d ∧ F d ≤ R (V ++ m.part V)

theorem start_decor {F : Ordinal.{0} → Ordinal.{0}} (h : Starts m F)
    (v : 0 < V.length) (p : Path IBLP.D (decor V m Y)) :
    ∃ d, R V < F d ∧ F d ≤ R (decor V m Y) := by
  have sub : V ++ m.part V <+: decor V m Y := List.prefix_append _ _
  obtain ⟨d,l,r⟩ := h v (p.trans (Path.ofPrefix sub))
  refine ⟨d,l,r.trans ?_⟩
  by_cases e : V ++ m.part V = decor V m Y
  · rw [e]
  exact (proper_lt (sound030.ofPath p) sub e).le

/-- A positive pivot follows the tail. A zero pivot gives two copies,
so the index of the second is strictly above the first tail's index. -/
theorem lower_decor {F : Ordinal.{0} → Ordinal.{0}} (f : Order.IsNormal F) (b : Starts m F)
    (v : 0 < V.length) (py : Path IBLP.D Y) (p : Path IBLP.D (decor V m Y)) :
    F (R Y) ≤ R (decor V m Y) := by
  induction sy : R Y using WellFoundedLT.induction generalizing V Y with
  | ind d ih =>
    by_cases ny : Y = []
    · subst Y
      obtain ⟨i,_,hi⟩ := start_decor b v p
      rw [←sy,rank_empty]
      exact (f.monotone (show 0 ≤ i from bot_le)).trans hi
    have q : Path IBLP.D (V ++ m.part V) := p.trans (Path.append _ _)
    have r := (sound030.ofPath q).rows
    rw [decor_join r] at p ⊢
    have sound := sound030.ofPath py
    have small (i) : R (op Y i) < d := (step_lt sound ⟨ny,i,rfl⟩).trans_eq sy
    have joint := sound030.ofPath p
    have n := (anchor V m r).has_more ny
    by_cases cut : (active Y).pivot = 0
    · let W := m.part V ++ Y.dropLast.map (anchor V m r).ren
      have e : op ((anchor V m r).join Y) 2 = series V W 2 := flat_cases r (m.nz V) py ny cut p 0
      have pk := p.next 2 (joint.always _)
      have lt := step_lt joint (Y:=op _ 2) ⟨n,2,rfl⟩
      rw [e] at pk lt
      have q1 : Path IBLP.D (series V W 1) := pk.trans (Path.append _ _)
      have q2 : Path IBLP.D (decor (series V W 1) m Y.dropLast) :=
        (copies_next v r Y.dropLast 1) ▸ pk
      have e1 : series V W 1 = decor V m Y.dropLast := copies_next v r Y.dropLast 0
      have lo : F (R Y.dropLast) ≤ R (series V W 1) := by
        rw [e1] at q1 ⊢
        exact ih _ (small 0) v (py.next 0 (sound.always _)) q1 rfl
      obtain ⟨i,l,h⟩ := start_decor b (by rw [series_len];omega) q2
      rw [show series V W 2 = _ from copies_next v r Y.dropLast 1] at lt
      rw [←sy,succ_eq sound ny cut]
      exact (f.monotone (Order.succ_le_iff.mpr (f.strictMono.lt_iff_lt.mp (lo.trans_lt l)))).trans
        (h.trans lt.le)
    rw [←sy,expand_lim sound (Nat.pos_of_ne_zero cut),f.map_iSup bddAbove_of_small]
    apply Ordinal.iSup_le_iff.mpr
    intro i
    have pk := p.next (i+2) (joint.always _)
    have lt := step_lt joint (Y:=op _ (i+2)) ⟨n,i+2,rfl⟩
    rw [pos_tail _ py (Nat.pos_of_ne_zero cut),←decor_join r] at pk lt
    exact (ih _ (small _) v (py.next _ (sound.always _)) pk rfl).trans lt.le

theorem block_fp {F : Ordinal.{0} → Ordinal.{0}} (f : Order.IsNormal F) (b : Starts m F)
    (v : 0 < V.length) (p : Path IBLP.D (cap V m)) :
    F (R (cap V m)) = R (cap V m) := by
  have q := p
  rw [cap] at q
  have g : Path IBLP.D (V ++ m.part V) := q.trans (Path.append _ _)
  have r := (sound030.ofPath g).rows
  have joint := sound030.ofPath p
  refine le_antisymm ?_ f.strictMono.le_apply
  conv => lhs; rw [expand_lim joint (by rw [pivot];decide),f.map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le_iff.mpr
  intro n
  have t := p.next (n+2) (joint.always _)
  have u := p.next (n+1+2) (joint.always _)
  have w := step_lt joint (Y:=op _ (n+1+2)) ⟨by rw [cap];simp,_,rfl⟩
  rw [block_op p r n] at t ⊢
  rw [block_op p r (n+1),Link.rep_next _ (n+2),←decor_join r] at u w
  exact (lower_decor f b v t u).trans w.le

end

theorem block_next (V : Diagram) (m : List Diagram) : V ++ block V (m++[[]]) =
    (V ++ block V m) ++ [⟨2,[0,1,V.length+1,(V ++ block V m).length+1],[]⟩]  := by
  rw [snoc,←List.append_assoc,List.length_append];rfl

theorem cap_eq (V : Diagram) (m : List Diagram) : V ++ block V (m++[[]]) = cap V (asBrick m) := block_next V m

def row (h u : ℕ) : Diagram := [⟨2,[0,1,h,u+1],[]⟩]

theorem endSeat (V : Diagram) (P : List Diagram) (Y : Diagram) :
    V ++ block V (P++[Y]) = (V ++ block V P) ++ seat (V.length+1) (V ++ block V P).length Y := by
  rw [snoc,←List.append_assoc,List.length_append]

theorem seat_name {U : Diagram} {h : ℕ} (r : Rows (U ++ row h U.length)) :
    (socket U (row h U.length) r (by simp [row])).ren = pushLine (fun t => U.length+1+t) := by
  let s := socket U (row h U.length) r (by simp [row])
  have e : s.addr = fun t => U.length+1+t := by
    funext t
    cases t with
    | zero => rfl
    | succ t => rw [Link.succ];simp [s,socket,row]
  change pushLine s.addr = _
  rw [e]

theorem seat_join {U : Diagram} {h : ℕ} (r : Rows (U ++ row h U.length)) (Y : Diagram) :
    U ++ seat h U.length Y = (socket U (row h U.length) r (by simp [row])).join Y := by
  rw [Link.join,seat_name,seat,←List.append_assoc];rfl

theorem seat_series (v : 0 < V.length) (P : List Diagram) (Y : Diagram) (n : ℕ) :
    let U := V ++ block V P
    series U (seat (V.length+1) U.length Y) n = V ++ block V (P ++ List.replicate n Y) := by
  intro U
  let W := seat (V.length+1) U.length Y
  have l : V.length < U.length := by
    have b := List.length_pos_iff.mpr (ne V P)
    rw [show U = V ++ block V P from rfl,List.length_append];omega
  induction n with
  | zero => simp [series,U]
  | succ n ih =>
    rw [List.replicate_succ',←List.append_assoc,endSeat,←ih,series,tile,
      slide_seat (by omega) le_rfl,series_len,slide,if_pos (by omega)]

theorem seat_step (v : 0 < V.length) (py : Path IBLP.D Y) (ny : Y ≠ [])
    (p : Path IBLP.D (V ++ block V (m++[Y]))) (n : ℕ) :
    0 < (active (V ++ block V (m++[Y]))).pivot ∧
    ∃ d : ℕ, d = (if (active Y).pivot = 0 then n+2 else 1) ∧ op (V ++ block V (m++[Y])) (n+2) =
      V ++ block V (m ++ List.replicate d (op Y (n+2))) := by
  let U := V ++ block V m
  rw [endSeat] at p ⊢
  have sub : U ++ row (V.length+1) U.length <+: U ++ seat (V.length+1) U.length Y := by
    rw [seat,←List.append_assoc];exact List.prefix_append _ _
  have r := (sound030.ofPath (p.trans (Path.ofPrefix sub))).rows
  rw [seat_join r] at p ⊢
  constructor
  · rw [Link.pivot_join _ (sound030.ofPath py) ny]
    cases (active Y).pivot with
    | zero => exact Nat.zero_lt_succ _
    | succ j => rw [Link.succ];omega
  by_cases cut : (active Y).pivot = 0
  · refine ⟨n+2,(if_pos cut).symm,?_⟩
    rw [flat_cases r (by simp [row]) py ny cut p n,seat_name,show op Y (n+2) = Y.dropLast by simp [op,cut]]
    exact seat_series v m _ _
  refine ⟨1,(if_neg cut).symm,?_⟩
  rw [pos_tail _ py (Nat.pos_of_ne_zero cut),←seat_join r, List.replicate_one,endSeat]

def Valid (P : List Diagram) := ∀ Y ∈ P, Path IBLP.D Y

theorem bounded (m : List Diagram) (g : Valid m) : Bounded (asBrick m) (phi (mass m + 1)) := by
  induction hm : mass m using WellFoundedLT.induction generalizing m with
  | ind d ih =>
    cases m using List.reverseRecOn with
    | nil =>
      subst d
      change Bounded (asBrick []) (phi (0+1))
      rw [zero_add]
      intro V a v p h
      have t := Ladder.bounded 0 (a:=a) (V:=V)
      rw [Nat.cast_zero,zero_add] at t
      exact t v p h
    | append_singleton P Y =>
      simp only [Valid,List.forall_mem_append,List.forall_mem_singleton] at g
      intro V a v p h
      have l := h.trans_lt ((phi_normal _).strictMono (Order.lt_succ a))
      by_cases ny : Y = []
      · subst Y
        have u := (mass_pop P).trans_eq hm
        have e := phi_fp (a:=a+1) (show (0 : Ordinal.{0}) < d+1 from Order.bot_lt_succ _)
        rw [phi,if_pos rfl] at e
        change Path IBLP.D (V ++ block V (P++[[]])) at p
        change R (V ++ block V (P++[[]])) ≤ _
        rw [cap_eq] at p ⊢
        exact bound_next (phi_normal _) (ih _ u _ g.1 rfl) v p l (phi_fp (Order.succ_lt_succ u)) e
      change Path IBLP.D (V ++ block V (P++[Y])) at p
      change R (V ++ block V (P++[Y])) ≤ _
      rw [expand_lim (sound030.ofPath p) (seat_step v g.2 ny p 0).1]
      apply Ordinal.iSup_le_iff.mpr
      intro n
      have q := p.next (n+2) ((sound030.ofPath p).always _)
      obtain ⟨j,_,r⟩ := (seat_step v g.2 ny p n).2
      rw [r] at q ⊢
      have u := (mass_down P g.2 ny (n+2) j).trans_eq hm
      have small : Valid (P ++ List.replicate j (op Y (n+2))) := by
        rw [Valid,List.forall_mem_append,List.forall_mem_replicate]
        exact ⟨g.1,.inr (g.2.next _ ((sound030.ofPath g.2).always _))⟩
      exact (ih _ u _ small rfl v q (a:=R V) (phi_normal _).strictMono.le_apply).trans
        (((phi_normal _).monotone (Order.succ_le_iff.mpr l)).trans_eq (phi_fp (Order.succ_lt_succ u)))

def floor (V : Diagram) := V ++ block V []
def trunk (V : Diagram) := floor V ++ row (V.length+1) (floor V).length

def top (V : Diagram) := trunk V ++
  [⟨3,[0,1,V.length+1,(floor V).length+1,(trunk V).length+1],[]⟩]

def joint (V : Diagram) (r : Rows (trunk V)) :=
  socket (floor V) (row (V.length+1) (floor V).length) r (by simp [row])

theorem top_cut (V : Diagram) : (active (top V)).pivot = 1 := by rw [top,lastLine];rfl

theorem top_op (p : Path IBLP.D (top V)) (r : Rows (trunk V)) (i : ℕ) :
    op (top V) (i+2) = (joint V r).rep (i+2) := by
  apply repeat_op _ p _ (top_cut V)
  · funext i
    rw [top,lastLine]
    cases i with
    | zero => rfl
    | succ i =>
      rw [Link.succ]
      change _ = (trunk V).length+(i+1)
      simp [Line.ap,Line.minPt,Line.pivot,Line.atN,Line.count];omega
  exact List.dropLast_concat

theorem joint_eq (r : Rows (trunk V)) (Y : Diagram) : (joint V r).join Y = V ++ block V [Y] := by
  rw [show [Y] = [] ++ [Y] from rfl,endSeat]
  exact (seat_join r Y).symm

theorem gamma_add {a b c : Ordinal.{0}} (h : a < gamma c) (l : b < gamma c) : a+b < gamma c := by
  have e := gamma_phi (show 0 < gamma c from bot_le.trans_lt (gamma_base _))
  rw [phi,if_pos rfl] at e
  have p := isPrincipal_add_omega0_opow (gamma c)
  rw [e] at p
  exact p h l

theorem top_bound (v : 0 < V.length) (p : Path IBLP.D (top V)) : R (top V) ≤ gamma (R V) := by
  have g : Path IBLP.D (trunk V) := p.trans (Path.append _ _)
  have r := (sound030.ofPath g).rows
  let s := joint V r
  have path (n : ℕ) : Path IBLP.D (s.rep n) := by
    match n with
    | 0 => exact Path.ofPrefix List.nil_prefix
    | 1 => rw [s.rep_next,show s.rep 0 = [] from rfl,s.join_empty];exact g
    | n+2 =>
      rw [←top_op p r]
      exact p.next _ ((sound030.ofPath p).always _)
  have base := gamma_base (R V)
  have z : 0 < gamma (R V) := bot_le.trans_lt base
  have o := gamma_closed z z
  rw [phi,if_pos rfl,opow_zero] at o
  have bound (n : ℕ) : R (s.rep n) < gamma (R V) := by
    induction n with
    | zero => change R [] < _;rw [rank_empty];exact z
    | succ n ih =>
      have e : s.rep (n+1) = V ++ block V [s.rep n] := (s.rep_next n).trans (joint_eq r _)
      rw [e]
      have u : Path IBLP.D (V ++ block V [s.rep n]) := e ▸ path (n+1)
      have l := gamma_closed z ih
      rw [phi,if_pos rfl] at l
      have m : mass [s.rep n]+1 < gamma (R V) := by simpa [mass] using gamma_add l o
      exact (bounded [s.rep n] (by simpa [Valid] using path n) v u (a:=R V) (phi_normal _).strictMono.le_apply).trans_lt
        (gamma_closed m (gamma_add base o))
  rw [expand_lim (sound030.ofPath p) (by rw [top_cut];decide)]
  exact Ordinal.iSup_le_iff.mpr fun n => (congrArg IBLP.Shift.R (top_op p r n)).trans_le (bound (n+2)).le

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem address : fromLimit 0 [2,1,1,1,1,1,1,1,2,1] = top four := by
  change run op (fromLimit 0 [2]) (List.replicate 7 1 ++ [2,1]) = _
  rw [from02]
  cbv

theorem path : Path IBLP.D (top four) := by
  rw [←address]
  change Path IBLP.D (run op (fromLimit 0 [2]) (List.replicate 7 1 ++ [2,1]))
  rw [from02]
  exact below_run Path.belowB _

theorem tbms_top_lt : R (fromLimit 0 [2,1,1,1,1,1,1,1,2,1]) < type Before := by
  rw [address]
  exact (top_bound (by decide) path).trans_lt (gamma_lt (YNext.one.trans_lt strict_bounds.1))

theorem tbms_window :
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,1,1]) < R (fromLimit 0 [2,1,1,1,1,1,1,1,2,1]) ∧
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,1]) < type Before ∧ type Before < R (fromLimit 0 [2,2]) := by
  refine ⟨?_,tbms_top_lt,Upstream.tbms_window.2⟩
  change R (op (fromLimit 0 [2,1,1,1,1,1,1,1,2,1]) 1) < _
  rw [address]
  exact step_lt (sound030.ofPath path) ⟨by decide,1,rfl⟩

#print axioms bounded
#print axioms top_bound
#print axioms tbms_top_lt
#print axioms tbms_window
end
end OrdinalBridge.TbmsLower.Beyond
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Beyond
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open scoped Ordinal
noncomputable section
variable {V X Y : Diagram} {m : List Diagram} {a b θ : Ordinal.{0}}

theorem op_le (p : Path IBLP.D X) {i j : ℕ} (l : i ≤ j) : R (op X i) ≤ R (op X j) := by
  by_cases e : op X i = op X j
  · rw [e]
  have s := sound030.ofPath p
  exact (proper_lt (s.next _) (s.nested l) e).le

theorem mass_reach (py : Path IBLP.D Y) (ny : Y ≠ []) (h : θ < mass (m++[Y])) (n : ℕ) :
    ∃ i ≥ n, θ < mass (m ++ List.replicate (if (active Y).pivot = 0 then i+2 else 1) (op Y (i+2))) := by
  rw [mass_app,mass,mass,add_zero] at h
  have s := sound030.ofPath py
  have h' : θ - mass m < ω ^ R Y := by
    rcases le_total (mass m) θ with l|l
    · exact (add_lt_add_iff_left (mass m)).mp ((Ordinal.add_sub_cancel_of_le l).trans_lt h)
    rw [Ordinal.sub_eq_zero_iff_le.mpr l];exact opow_pos _ omega0_pos
  obtain ⟨c,hc,k,hk⟩ := (lt_omega0_opow (rank_pos s ny).ne').mp h'
  have upper : θ ≤ mass m + (θ - mass m) := by
    rcases le_total (mass m) θ with l|l
    · exact (Ordinal.add_sub_cancel_of_le l).ge
    exact l.trans le_self_add
  by_cases cut : (active Y).pivot = 0
  · rw [succ_eq s ny cut,Order.lt_succ_iff] at hc
    refine ⟨n+k,by omega,?_⟩
    rw [if_pos cut,mass_app,mass_replicate,show op Y (n+k+2) = Y.dropLast by simp [op,cut]]
    have m1 := mul_le_mul_of_nonneg_right ((isNormal_opow one_lt_omega0).monotone hc)
      (show (0 : Ordinal.{0}) ≤ k from bot_le)
    have m2 := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=Ordinal.{0}) |>.mpr (show k ≤ n+k+2 by omega))
      (show (0 : Ordinal.{0}) ≤ ω ^ R Y.dropLast from bot_le)
    exact upper.trans_lt (add_lt_add_right (hk.trans_le (m1.trans m2)) _)
  rw [expand_lim s (Nat.pos_of_ne_zero cut),Ordinal.lt_iSup_iff] at hc
  obtain ⟨j,hj⟩ := hc
  refine ⟨n+j,by omega,?_⟩
  rw [if_neg cut,mass_app,mass_replicate,Nat.cast_one,mul_one]
  have h1 := hj.trans_le (op_le py (show j+2 ≤ n+j+2 by omega))
  exact upper.trans_lt (add_lt_add_right (hk.trans (opow_mul_lt_opow (natCast_lt_omega0 k) h1)) _)

theorem block_strict (p : Path IBLP.D (V ++ block V m)) : R V < R (V ++ block V m) := by
  apply proper_lt (sound030.ofPath p) (List.prefix_append _ _)
  intro eq
  have := congrArg List.length eq
  rw [List.length_append] at this
  have := List.length_pos_iff.mpr (ne V m)
  omega

theorem block_fixed (v : 0 < V.length) (g : Valid m) (p : Path IBLP.D (V ++ block V m))
    (h : θ < mass m) : phi θ (R (V ++ block V m)) = R (V ++ block V m) := by
  induction hm : mass m using WellFoundedLT.induction generalizing m V θ with
  | ind d ih =>
    cases m using List.reverseRecOn with
    | nil => exact (not_lt_of_ge (show mass [] ≤ θ from bot_le) h).elim
    | append_singleton P Y =>
      simp only [Valid,List.forall_mem_append,List.forall_mem_singleton] at g
      by_cases ny : Y = []
      · subst Y
        have u := (mass_pop P).trans_eq hm
        rw [mass_app,mass,rank_empty,opow_zero,mass,add_zero] at h
        apply Ladder.fixed_lower (θ:=mass P) _ (Order.lt_succ_iff.mp h)
        rw [cap_eq] at p ⊢
        apply block_fp (phi_normal _) _ v p
        intro X x t
        change Path IBLP.D (X ++ block X P) at t
        have r : R (X ++ block X P) ∈ Set.range (phi (mass P)) := by
          by_cases z : mass P = 0
          · cases P with
            | nil =>
              refine ⟨R (X ++ block X []),?_⟩
              exact Ladder.block_fixed (m:=0) x t
            | cons Y P =>
              have bnd : 0 < mass (Y::P) := (opow_pos _ omega0_pos).trans_le le_self_add
              exact (bnd.ne' z).elim
          rw [phi_pos_eq z,mem_range_derivFamily (f:=lower _) (fun i => phi_normal i)]
          intro i
          exact ih _ u x g.1 t i.property rfl
        obtain ⟨a,ha⟩ := r
        exact ⟨a,(block_strict t).trans_eq ha.symm,ha.le⟩
      have snd := sound030.ofPath p
      refine le_antisymm ?_ (phi_normal _).strictMono.le_apply
      conv => lhs; rw [expand_lim snd (seat_step v g.2 ny p 0).1,(phi_normal θ).map_iSup bddAbove_of_small]
      apply Ordinal.iSup_le_iff.mpr
      intro n
      obtain ⟨j,l,w⟩ := mass_reach g.2 ny h n
      have q := p.next (j+2) (snd.always _)
      have o := op_le p (Nat.add_le_add_right l 2)
      have b := step_lt snd (Y:=op _ (j+2)) ⟨List.ne_nil_of_length_pos (by rw [List.length_append];omega),_,rfl⟩
      obtain ⟨r,rfl,e⟩ := (seat_step v g.2 ny p j).2
      rw [e] at q o b
      have u := (mass_down P g.2 ny (j+2) (if (active Y).pivot = 0 then j+2 else 1)).trans_eq hm
      have small : Valid (P ++ List.replicate (if (active Y).pivot = 0 then j+2 else 1) (op Y (j+2))) := by
        rw [Valid,List.forall_mem_append,List.forall_mem_replicate]
        exact ⟨g.1,.inr (g.2.next _ ((sound030.ofPath g.2).always _))⟩
      exact ((phi_normal _).monotone o).trans ((ih _ u v small q w rfl).le.trans b.le)

theorem top_rank (v : 0 < V.length) (p : Path IBLP.D (top V)) : R (top V) = gamma (R V) := by
  have g : Path IBLP.D (trunk V) := p.trans (Path.append _ _)
  have r := (sound030.ofPath g).rows
  let s := joint V r
  have e (n : ℕ) : s.rep (n+1) = V ++ block V [s.rep n] := (s.rep_next n).trans (joint_eq r _)
  have path (n : ℕ) : Path IBLP.D (s.rep n) := by
    match n with
    | 0 => exact Path.ofPrefix List.nil_prefix
    | 1 => rw [s.rep_next,show s.rep 0 = [] from rfl,s.join_empty];exact g
    | n+2 =>
      rw [←top_op p r]
      exact p.next _ ((sound030.ofPath p).always _)
  have lowerBound (n : ℕ) : stage (R V) n ≤ R (s.rep (n+1)) := by
    have u := path (n+1)
    rw [e] at u ⊢
    induction n with
    | zero => exact Order.succ_le_iff.mpr (block_strict u)
    | succ n ih =>
      have w := path (n+1)
      rw [e] at w
      have b := ih w
      rw [←e] at b
      have eq : mass [s.rep (n+1)] = ω ^ R (s.rep (n+1)) := by simp [mass]
      have h := b.trans (show R (s.rep (n+1)) ≤ mass [s.rep (n+1)] from
        ((isNormal_opow one_lt_omega0).strictMono.le_apply).trans_eq eq.symm)
      have l : 0 < stage (R V) n := by
        cases n with
        | zero => exact Order.bot_lt_succ _
        | succ n => exact phi_positive _ _
      rw [stage,phi_pos_eq l.ne',derivFamily_zero]
      apply nfpFamily_le_fp (fun i => (phi_normal _).monotone) bot_le
      intro i
      exact (block_fixed v (by simpa [Valid] using path (n+1)) u (i.property.trans_le h)).le
  refine le_antisymm (top_bound v p) (Ordinal.iSup_le_iff.mpr ?_)
  intro n
  have mono := (show stage (R V) n ≤ stage (R V) (n+1) from diagonal_strict.le_apply)
  have u := step_lt (sound030.ofPath p) (Y:=op _ (n+2)) ⟨by simp [top],_,rfl⟩
  rw [top_op p r] at u
  exact mono.trans ((lowerBound (n+1)).trans u.le)

theorem tbms_top_rank : R (fromLimit 0 [2,1,1,1,1,1,1,1,2,1]) = gamma (R (fromLimit 0 [1])) := by
  rw [address,from01];exact top_rank (by decide) path

#print axioms block_fixed
#print axioms tbms_top_rank
end
end OrdinalBridge.TbmsLower.Beyond
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Beyond
open Ordinal TBMS.PTO
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {I : Levels L}
  {q r : ℕ} {a b : Ordinal.{0}}

theorem Can.next (h : Can W I r a) (lo : ∀ n, L (I.i n) r) (l : L r q) :
    Can W I q (a+1) := by
  intro k x y e
  rw [Val]
  refine ⟨{q},fun f c C D g b hb => ?_⟩
  have e' := c.keep q (by simp) x (by simp) y (by simp) e
  have m : f x ∈ ({x,y} : Finset X).image f := by simp
  obtain ⟨u,v,p,uv,vx⟩ := supplyPair e' l (g _ m)
  exact ⟨f x,⟨_,m,le_rfl⟩,g _ m,{u,v},by simp [Good,p,p.next (W.weaken uv (lo _))],
    by simp [To,W.weaken vx (lo k),W.weaken (W.trans uv vx) (lo k)],(h _ uv).down (Order.lt_succ_iff.mp hb)⟩

theorem can_sup {f : ℕ → Ordinal.{0}} (h : ∀ n, ∃ r, L r q ∧ Can W I r (f n)) :
    Can W I q (⨆ n, f n) := by
  intro k x y e
  rw [Val]
  refine ⟨{q},fun v c C D g b hb => ?_⟩
  obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp hb
  obtain ⟨r,l,t⟩ := h n
  have e' := c.keep q (by simp) x (by simp) y (by simp) e
  rw [Finset.image_insert,Finset.image_singleton] at g ⊢
  exact (t k (W.weaken e' l)).step g hn

variable [IsWellOrder ℕ L]

theorem Can.gamma (h : Can W I r a) (lo : ∀ n, L (I.i n) r)
    (gap : typein L r + ω ≤ typein L q) : Can W I q (gamma a) := by
  have lt (n : ℕ) : typein L r + (n+1 : ℕ) < typein L q :=
    ((add_lt_add_iff_left _).mpr (natCast_lt_omega0 _)).trans_le gap
  choose j eq using fun n => typein_surj L ((lt n).trans (typein_lt_type L q))
  have small (n) : L r (j n) := (typein_lt_typein L).mp (by rw [eq];simp)
  have step (n) : L (j n) (j (n+1)) := (typein_lt_typein L).mp (by rw [eq,eq];simp)
  have val (n) : Can W I (j n) (stage a n) := by
    induction n with
    | zero => exact h.next lo (small 0)
    | succ n ih => exact ih.diag (fun i => _root_.trans (lo i) (small n)) (step _)
  exact can_sup fun n => ⟨j n,(typein_lt_typein L).mp ((eq n).trans_lt (lt n)),val n⟩

/-- The supremum of successive diagonal fixed points. -/
def gammaLimit (a : Ordinal.{0}) := ⨆ n : ℕ, gamma^[n] a

theorem static_limit {Y : Type} {R : Y → Y → Prop} [w : IsWellOrder Y R] (W : Static L R)
    (ha : ω+a+ω*ω < type L) : gammaLimit a ≤ type R := by
  letI o := IsWellOrder.linearOrder R
  letI wf : WellFoundedLT Y := ⟨w.wf⟩
  let b := ω+a
  have ob : ω ≤ b := le_self_add
  have small (n : ℕ) : (n : Ordinal.{0}) < type L :=
    (natCast_lt_omega0 n).trans_le (ob.trans (le_self_add.trans ha.le))
  choose i hi using fun n => typein_surj L (small n)
  let I : Levels L := ⟨i,fun n => (typein_lt_typein L).mp (by rw [hi,hi];simp)⟩
  have base (n : ℕ) : b+ω*n < type L :=
    ((add_lt_add_iff_left b).mpr (mul_lt_mul_of_pos_left (natCast_lt_omega0 n) omega0_pos)).trans ha
  choose q hq using fun n => typein_surj L (base n)
  have can (n : ℕ) : Can W I (q n) (gamma^[n] a) := by
    induction n with
    | zero =>
      apply can_height (c0:=ω)
      · intro m; change typein L (i m) < ω;rw [hi];exact natCast_lt_omega0 m
      rw [hq,Nat.cast_zero,mul_zero,add_zero];exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      apply ih.gamma
      · intro m
        apply (typein_lt_typein L).mp
        change typein L (i m) < _
        rw [hi,hq];exact (natCast_lt_omega0 _).trans_le (ob.trans le_self_add)
      rw [hq,hq,Nat.cast_succ,mul_add_one,add_assoc]
  exact Ordinal.iSup_le_iff.mpr fun n => (can n 0 (W.initial _)).bound (fun _ _ => typein_lt_type R _)

theorem gammaLimit_lt (ha : a < type Before) : gammaLimit a < type Before := by
  have m := isPrincipal_mul_omega0_opow_opow Tower.delta
  rw [Tower.fixed,Tower.fixed] at m
  have l := delta_add (delta_add Tower.omega_lt (ha.trans_eq native_delta)) (m Tower.omega_lt Tower.omega_lt)
  obtain ⟨n,hn⟩ := Tower.exists_gt l
  letI : IsWellOrder ℕ (Fair.Lt (Tower.rel n)) := Tower.wo (n+1)
  exact ((static_limit (Fair.witness (Tower.rel n)) hn).trans_lt (Tower.below (n+1))).trans_eq native_delta.symm

open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR OneY.PairPTO
variable {V : Diagram}

/-- The three rows following the original prefix. -/
def triad (V : Diagram) : Diagram :=
  [⟨1,[0,1,V.length+1],[]⟩,⟨2,[0,1,V.length+1,V.length+2],[]⟩,
    ⟨3,[0,1,V.length+1,V.length+2,V.length+3],[]⟩]

theorem triad_eq (V : Diagram) : V ++ triad V = top V := by
  simp [top,trunk,floor,block,Ladder.block,row,triad]

theorem triad_series (v : 0 < V.length) (n : ℕ) :
    series V (triad V) (n+1) = top (series V (triad V) n) := by
  rw [series,←triad_eq]
  congr 1
  simp [tile,triad,pushLine,slide,series_len,show 1 < V.length+1 by omega,
    show ¬V.length+2 < V.length+1 by omega,show ¬V.length+3 < V.length+1 by omega]
  all_goals omega

theorem triad_rank (v : 0 < V.length) (p : Path IBLP.D (latch V (triad V))) :
    R (latch V (triad V)) = gammaLimit (R V) := by
  have paths (n : ℕ) : Path IBLP.D (series V (triad V) n) := by
    match n with
    | 0 => exact p.trans ((Path.append _ _).trans (Path.append _ _))
    | 1 => rw [series_one];exact p.trans (Path.append _ _)
    | n+2 => rw [←full_latch p];exact p.next _ ((sound030.ofPath p).always _)
  have ranks (n : ℕ) : R (series V (triad V) n) = gamma^[n] (R V) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have a := paths (n+1)
      rw [triad_series v] at a ⊢
      rw [top_rank (by rw [series_len];omega) a,ih,Function.iterate_succ_apply']
  rw [limit_latch p,gammaLimit]
  apply le_antisymm
  · exact Ordinal.iSup_le_iff.mpr fun n => (ranks (n+2)).trans_le (Ordinal.le_iSup _ (n+2))
  apply Ordinal.iSup_le_iff.mpr
  intro n
  have inc (n : ℕ) : gamma^[n] (R V) < gamma^[n+1] (R V) := by
    rw [Function.iterate_succ_apply'];exact gamma_base _
  exact ((inc n).trans (inc (n+1))).le.trans ((ranks (n+2)).ge.trans (Ordinal.le_iSup _ n))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem next_address : fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1] = latch four (triad four) := by
  change run op (fromLimit 0 [2]) (List.replicate 7 1 ++ [2,2] ++ List.replicate 7 1) = _
  rw [from02]
  cbv

theorem next_path : Path IBLP.D (latch four (triad four)) := by
  rw [←next_address]
  change Path IBLP.D (run op (fromLimit 0 [2]) (List.replicate 7 1 ++ [2,2] ++ List.replicate 7 1))
  rw [from02]
  exact below_run Path.belowB _

theorem tbms_next_rank : R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1]) =
    gammaLimit (R (fromLimit 0 [1])) := by
  rw [next_address,from01];exact triad_rank (by decide) next_path

theorem tbms_next_lt : R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1]) < type Before := by
  rw [tbms_next_rank,from01];exact gammaLimit_lt (YNext.one.trans_lt strict_bounds.1)

theorem tbms_next_window :
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,1]) < R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1]) ∧
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1]) < type Before ∧ type Before < R (fromLimit 0 [2,2]) := by
  refine ⟨?_,tbms_next_lt,Upstream.tbms_window.2⟩
  rw [next_address,address,←triad_eq]
  exact proper_lt (sound030.ofPath next_path) (List.prefix_append _ _) (by decide)

#print axioms gammaLimit_lt
#print axioms tbms_next_rank
#print axioms tbms_next_window
end
end OrdinalBridge.TbmsLower.Beyond
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Beyond
open Ordinal TBMS.PTO
open scoped Ordinal
noncomputable section
variable {a b : Ordinal.{0}}

abbrev diag (a : Ordinal.{0}) := phi a 0
abbrev enumerator : Ordinal.{0} → Ordinal.{0} := deriv diag

theorem diag_normal : Order.IsNormal diag := by
  refine ⟨diagonal_strict,?_⟩
  intro a ha b hb
  let S := fun j : Set.Iio a => diag j.val
  have u : (⨆ j, S j) ≤ b := Ordinal.iSup_le_iff.mpr fun j => hb ⟨j.val,j.property,rfl⟩
  rw [diag,phi_pos_eq ha.ne_bot,derivFamily_zero]
  refine le_trans (nfpFamily_le_fp (fun i => (phi_normal _).monotone) bot_le ?_) u
  intro i
  letI : Nonempty (Set.Iio a) := ⟨i⟩
  change phi i.val _ ≤ _
  rw [(phi_normal _).map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le_iff.mpr
  intro j
  let t : Set.Iio a := ⟨max (Order.succ i.val) j.val,max_lt (ha.succ_lt i.property) j.property⟩
  have p : i.val < t.val := (Order.lt_succ i.val).trans_le (le_max_left ..)
  have q : S j ≤ S t := diagonal_strict.monotone (le_max_right ..)
  exact ((phi_normal _).monotone q).trans ((phi_fp p).le.trans (Ordinal.le_iSup S t))

theorem gamma_eq (a : Ordinal.{0}) : gamma a = nfp diag (a+1) := by
  have e (n : ℕ) : stage a n = diag^[n] (a+1) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [stage,ih,Function.iterate_succ_apply']
  apply eq_of_forall_lt_iff;intro b;rw [gamma,Ordinal.lt_iSup_iff,lt_nfp_iff];simp_rw [e]

theorem enum_approx (h : b < enumerator a) :
    ∃ c n, b < diag^[n] c ∧ (c = 0 ∨ ∃ u < a, c = enumerator u + 1) := by
  induction a using Ordinal.limitRecOn with
  | zero =>
    rw [enumerator,deriv_zero_right,lt_nfp_iff] at h
    obtain ⟨n,hn⟩ := h;exact ⟨_,_,hn,.inl rfl⟩
  | add_one a _ =>
    rw [enumerator,deriv_add_one,lt_nfp_iff] at h
    obtain ⟨n,hn⟩ := h;exact ⟨_,_,hn,.inr ⟨a,Order.lt_succ _,rfl⟩⟩
  | limit a ha ih =>
    rw [enumerator,deriv_limit _ ha,Ordinal.lt_iSup_iff] at h
    obtain ⟨i,hi⟩ := h
    obtain ⟨c,n,hc,h'⟩ := ih _ i.property hi
    refine ⟨c,n,hc,h'.imp_right ?_⟩
    rintro ⟨u,hu,r⟩
    exact ⟨u,hu.trans i.property,r⟩

variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {I J : Levels L}
  {k q r : ℕ} {x y : X} {S : Finset X}

theorem stock_diag (s : ∀ k, Stock W I k x y a) (e : W.edge q x y) (l : ∀ i, L (I.i i) q) :
    ∀ k, Stock W I k x y (diag a) := by
  intro k C D f
  obtain ⟨u,v,p,uv,vx⟩ := supplyPair e (l (k+2)) f
  have ux := W.trans uv vx
  have uy := W.trans ux (W.weaken e (l _))
  obtain ⟨T,g,b,t⟩ := s (k+1) ∅ {u} (by simp [Fit,To,ux])
  have guard : Guard W I k u T a := ⟨fun z hz => (g z hz).2 _ (Finset.mem_singleton_self _),
    t.down (Order.lt_succ a).le⟩
  obtain ⟨K,sK⟩ := guard.val.support
  have good : Good W I k C D (insert u T) := (Finset.forall_mem_insert ..).mpr
    ⟨p,fun z hz => p.next (W.weaken (guard.edge _ hz) (I.lt (k+1)))⟩
  have ud := W.weaken uy (I.lt (k+1))
  have dest : To W (I.i (k+1)) (insert u T) y := (Finset.forall_mem_insert ..).mpr ⟨ud,b⟩
  obtain ⟨w,c,g',b'⟩ := reindex uy (Finset.mem_insert_self ..) good dest (I.lt (k+1)) (insert (I.i (k+2)) K)
  rw [Finset.image_insert] at g' b'
  have guard' := guard.copy K sK c
  have m : ∀ z ∈ ({u} : Finset X), To W (I.i (k+1)) (insert (w u) (T.image w)) z := by simpa
  have h : Val W I k {u} (0+1) := by rw [zero_add];exact .one
  obtain ⟨A,d,j,z⟩ := guard'.grow (b'.next ud) m (by simpa [To] using W.weaken ud (I.lt k))
    (boost W I k _ guard' h m) (phi_positive ..) (g' _ (Finset.mem_insert_self ..))
  exact ⟨_,d,j,z.down (Order.lt_succ _).le⟩

theorem enum_boost (l : ∀ n, L (I.i n) (J.i 0)) (h : ∀ n, L (I.i n) (J.i 1))
    (s : Val W J 0 S (a+1)) (e : ∀ t ∈ S, W.edge (J.i 1) x t) :
    Val W I k (insert x S) (enumerator a) := by
  induction a using WellFoundedLT.induction generalizing x S k with
  | ind a ih =>
    obtain ⟨K,d⟩ := s.support
    rw [Val]
    refine ⟨insert (J.i 1) K,fun f c C D g b hb => ?_⟩
    rw [Finset.image_insert] at g ⊢
    have fx := g _ (Finset.mem_insert_self ..)
    have good : Good W J 0 ∅ {f x} (S.image f) := by
      intro y hy
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
      have et := c.keep _ (Finset.mem_insert_self ..) _ (Finset.mem_insert_self ..) _ (Finset.mem_insert_of_mem ht) (e t ht)
      simp [Fit,To,et]
    obtain ⟨a',n,hn,base⟩ := enum_approx hb
    have start : ∃ u < a + 1, a' = 0 ∨ ∃ v < a, u = v + 1 ∧ a' = enumerator v + 1 := by
      rcases base with h0|⟨u,hu,h0⟩
      · exact ⟨0,bot_le.trans_lt (Order.lt_succ a),.inl h0⟩
      exact ⟨u+1,Order.succ_lt_succ hu,.inr ⟨u,hu,rfl,h0⟩⟩
    obtain ⟨u,hu,b0⟩ := start
    obtain ⟨z,⟨y,hy,zy⟩,v,U,g',bz,sU⟩ := (d f (c.restrict (Finset.subset_insert ..)
      (Finset.subset_insert ..))).step good hu
    have ex := v.2 _ (Finset.mem_singleton_self _)
    have eu := fun t ht => (g' t ht).2 _ (Finset.mem_singleton_self _)
    have supply : ∀ i, Stock W I i (f x) z a' := by
      intro i C' D' f'
      rcases b0 with h0|⟨j,hj,rfl,h0⟩
      · rw [h0,zero_add]
        exact ⟨{f x},by simpa [Good],by simpa [To] using W.weaken ex (h i),.one⟩
      rw [h0]
      have H : Guard W I i (f x) ∅ 0 := ⟨by simp,.zero⟩
      have high : To W (I.i (i+1)) (insert (f x) ∅) z := by simpa [To] using W.weaken ex (h (i+1))
      have low := fun t ht => W.weaken (bz t ht) (l i)
      have m : ∀ t ∈ U, To W (I.i (i+1)) (insert (f x) ∅) t := by
        intro t ht;simpa [To] using W.weaken (eu t ht) (h (i+1))
      have o := (phi_positive (enumerator j) 0).trans_eq (deriv_fp diag_normal j)
      exact H.grow high m low (by simpa using (ih j hj (k:=i) sU eu)) o f'
    have it (j : ℕ) : ∀ i, Stock W I i (f x) z (diag^[j] a') := by
      induction j with
      | zero => exact supply
      | succ j ij => rw [Function.iterate_succ_apply'];exact stock_diag ij ex h
    obtain ⟨A,p,r,t⟩ := it n k C D fx
    exact ⟨z,⟨y,Finset.mem_insert_of_mem hy,zy⟩,fx.next (W.weaken ex (h _)),A,p,r,
      t.down (hn.trans (Order.lt_succ _)).le⟩

variable [IsWellOrder ℕ L]

theorem Can.enum (s : Can W J r (a+1)) (lo : ∀ n, L (I.i n) (J.i 0))
    (hi : ∀ n, L (J.i n) r) (l : L r q) : Can W I q (enumerator a) := by
  intro k x y e
  rw [Val]
  refine ⟨{q},fun f c C D g b hb => ?_⟩
  have e' := c.keep q (by simp) x (by simp) y (by simp) e
  have m : f x ∈ ({x,y} : Finset X).image f := by simp
  obtain ⟨u,v,p,uv,vx⟩ := supplyPair e' l (g _ m)
  obtain ⟨w,vw,wx⟩ := TbmsLower.split e' l vx
  have uw := W.trans uv vw
  have h := fun n => _root_.trans (lo n) (J.lt 0)
  have val : Val W I k (insert u {v,w}) (enumerator a) :=
    enum_boost lo h (s _ vw) (by simp [W.weaken uv (hi 1),W.weaken uw (hi 1)])
  have tr := fun n => _root_.trans (lo n) (hi 0)
  refine ⟨f x,⟨_,m,le_rfl⟩,g _ m,_,?_,?_,val.down hb.le⟩
  · simp [Good,p,p.next (W.weaken uv (tr _)),p.next (W.weaken uw (tr _))]
  simp [To,W.weaken (W.trans uv vx) (tr k),W.weaken vx (tr k),W.weaken wx (tr k)]

theorem static_enum {Y : Type} {R : Y → Y → Prop} [w : IsWellOrder Y R] (W : Static L R)
    (ha : ω*ω+(a+1)+ω < type L) : nfp enumerator (a+1) ≤ type R := by
  letI o := IsWellOrder.linearOrder R
  letI wf : WellFoundedLT Y := ⟨w.wf⟩
  let b := ω*ω+(a+1)
  have ob : ω*ω ≤ b := le_self_add
  have small (d n : ℕ) : ω*d+n < ω*ω := by
    refine lt_of_lt_of_le (add_lt_add_right (natCast_lt_omega0 n) _) ?_
    rw [←mul_add_one]
    exact mul_le_mul_of_nonneg_left (by simp) bot_le
  choose i hi using fun d n => typein_surj L ((small d n).trans_le (ob.trans (le_self_add.trans ha.le)))
  let I (d : ℕ) : Levels L := ⟨i d,fun n => (typein_lt_typein L).mp (by rw [hi,hi];simp)⟩
  have base (n : ℕ) : b+n < type L := ((add_lt_add_iff_left b).mpr (natCast_lt_omega0 _)).trans ha
  choose q hq using fun n => typein_surj L (base n)
  have low (d n j) : L ((I d).i j) (q n) := by
    apply (typein_lt_typein L).mp
    change typein L (i d j) < _
    rw [hi,hq];exact (small d j).trans_le (ob.trans le_self_add)
  have inc (n) : L (q n) (q (n+1)) := (typein_lt_typein L).mp (by rw [hq,hq];simp)
  have can (n d : ℕ) : Can W (I d) (q (2*n)) (enumerator^[n] (a+1)) := by
    induction n generalizing d with
    | zero =>
      apply can_height (c0:=ω*ω)
      · intro m;change typein L (i d m) < _;rw [hi];exact small _ _
      rw [hq,Nat.mul_zero,Nat.cast_zero,add_zero];exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Nat.mul_succ]
      apply ((ih (d+1)).next (low _ _) (inc _)).enum _ (low _ _) (inc _)
      intro m
      apply (typein_lt_typein L).mp
      change typein L (i d m) < typein L (i (d+1) 0)
      rw [hi,hi,Nat.cast_zero,add_zero,Nat.cast_succ,mul_add_one]
      exact add_lt_add_right (natCast_lt_omega0 _) _
  apply le_of_forall_lt
  intro u hu
  obtain ⟨n,hn⟩ := lt_nfp_iff.mp hu
  exact hn.trans_le ((can n 0 0 (W.initial _)).bound (fun _ _ => typein_lt_type R _))

theorem enum_fixed_lt (ha : a < type Before) : nfp enumerator (a+1) < type Before := by
  have m := isPrincipal_mul_omega0_opow_opow Tower.delta
  rw [Tower.fixed,Tower.fixed] at m
  have o := Tower.omega_lt
  have l := delta_add (delta_add (m o o) (delta_add (ha.trans_eq native_delta) (one_lt_omega0.trans o))) o
  obtain ⟨n,hn⟩ := Tower.exists_gt l
  letI : IsWellOrder ℕ (Fair.Lt (Tower.rel n)) := Tower.wo (n+1)
  exact ((static_enum (Fair.witness (Tower.rel n)) hn).trans_lt (Tower.below (n+1))).trans_eq native_delta.symm

open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR OneY.PairPTO

def triadBrick : Brick := by
  refine ⟨triad,by simp [triad],by simp [triad],?_⟩
  intro V U v L i e
  simp [triad,pushLine,slide,e,show 1 < V.length+1 by omega,
    show ¬V.length+2 < V.length+1 by omega,show ¬V.length+3 < V.length+1 by omega]
  all_goals omega

theorem triad_bound : Bounded triadBrick enumerator := by
  intro V a v p h
  change Path IBLP.D (V ++ triad V) at p
  change R (V ++ triad V) ≤ _
  rw [triad_eq] at p ⊢
  rw [top_rank v p,gamma_eq,enumerator,deriv_add_one]
  exact nfp_monotone diag_normal.monotone (Order.succ_le_succ h)

theorem triad_start : Starts triadBrick enumerator := by
  intro V v p
  change Path IBLP.D (V ++ triad V) at p
  change ∃ d, _ ∧ _ ≤ R (V ++ triad V)
  rw [triad_eq] at p ⊢
  rw [top_rank v p]
  have g : gamma (R V) ∈ Set.range enumerator := by
    rw [enumerator,mem_range_deriv diag_normal,gamma_eq]
    exact nfp_fp diag_normal _
  obtain ⟨d,hd⟩ := g
  exact ⟨_,(gamma_base _).trans_eq hd.symm,hd.le⟩

theorem cap_rank {V : Diagram} (v : 0 < V.length) (p : Path IBLP.D (cap V triadBrick)) :
    R (cap V triadBrick) = nfp enumerator (R V+1) := by
  have base : R V < R (cap V triadBrick) := by
    apply proper_lt (sound030.ofPath p) ((List.prefix_append ..).trans (List.prefix_append ..))
    intro e
    have := congrArg List.length e
    simp [cap] at this
  have f := isNormal_deriv diag
  have fixed := block_fp f triad_start v p
  refine le_antisymm ?_ (nfp_le_fp f.monotone (Order.succ_le_iff.mpr base) fixed.le)
  have k := nfp_fp f (R V+1)
  have j : R V < nfp enumerator (R V+1) := Order.succ_le_iff.mp (le_nfp _ _)
  refine bound_next f triad_bound v p j k ?_
  have u := (congrArg diag k.symm).trans ((deriv_fp diag_normal _).trans k)
  have l := phi_fp (a:=0) (show 0 < nfp (deriv diag) (R V+1) from bot_le.trans_lt j)
  rw [phi,if_pos rfl] at l
  unfold diag at u
  rwa [u] at l

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem cap_address : fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1] = cap four triadBrick := by
  change run op (fromLimit 0 [2]) (List.replicate 7 1 ++ [2,2] ++ List.replicate 6 1) = _
  rw [from02]
  cbv

theorem cap_path : Path IBLP.D (cap four triadBrick) := by
  rw [←cap_address]
  change Path IBLP.D (run op (fromLimit 0 [2]) (List.replicate 7 1 ++ [2,2] ++ List.replicate 6 1))
  rw [from02]
  exact below_run Path.belowB _

theorem tbms_cap_rank : R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1]) =
    nfp enumerator (R (fromLimit 0 [1])+1) := by
  rw [cap_address,from01];exact cap_rank (by decide) cap_path

theorem tbms_cap_lt : R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1]) < type Before := by
  rw [tbms_cap_rank,from01];exact enum_fixed_lt (YNext.one.trans_lt strict_bounds.1)

theorem tbms_cap_window :
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1]) < R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1]) ∧
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1]) < type Before ∧ type Before < R (fromLimit 0 [2,2]) := by
  refine ⟨?_,tbms_cap_lt,Upstream.tbms_window.2⟩
  rw [next_address,cap_address]
  exact step_lt (sound030.ofPath cap_path) ⟨by decide,1,by cbv⟩

#print axioms diag_normal
#print axioms enum_boost
#print axioms enum_fixed_lt
#print axioms tbms_cap_rank
#print axioms tbms_cap_window
end
end OrdinalBridge.TbmsLower.Beyond
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Beyond
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open IBLP.Shift.Tiles IBLP.Shift.Tiles.Mode
open scoped Ordinal
noncomputable section
variable {V : Diagram}

def unitRows (V : Diagram) : Diagram :=
  [⟨1,[0,1,V.length+1],[]⟩,⟨2,[0,1,V.length+1,V.length+2],[]⟩,
    ⟨1,[V.length+1,V.length+2,V.length+3],[]⟩]

def layer (V : Diagram) := V ++ unitRows V

theorem layer_trunk (V : Diagram) : layer V = trunk V ++ [three (V.length+1) (V.length+2) (V.length+3)] := by
  simp [layer,unitRows,trunk,floor,block,Ladder.block,row,three]

theorem layer_cut (V : Diagram) : 0 < (active (layer V)).pivot := by
  rw [layer_trunk,lastLine]; exact Nat.zero_lt_succ _

theorem trunk_eq (V : Diagram) : trunk V = after V ++ [quad 0 1 (V.length+1) (V.length+2)] := by
  simp [trunk,floor,block,Ladder.block,row,after,quad]

theorem trunk_len (V : Diagram) : (trunk V).length = V.length+2 := by simp [trunk_eq,after]

theorem road (v : 0 < V.length) : Road (trunk V) 1 [V.length+1] (V.length+2) := by
  rw [trunk_eq]
  apply Road.more (T:=[]) (y:=V.length+1)
  · apply Road.last
    refine ⟨by omega,by simp [after],?_⟩
    rw [lineInitial (List.prefix_append ..) (by simp [after]) (by omega),after,last_new _ _ rfl];rfl
  refine ⟨by omega,by simp [after],?_⟩
  rw [last_new _ _ (by simp [after])];rfl

theorem layer_op (v : 0 < V.length) (n : ℕ) :
    op (layer V) (n+2) = trunk V ++ (narrow 0).fitted (V.length+2) (V.length+3) [V.length+1] (n+1) := by
  have pk : layer V = (narrow 0).pack (after V) (V.length+1) (V.length+2) := by
    rw [layer_trunk,trunk_eq];rfl
  have d : (copies (layer V) (n+1)).dropLast =
      trunk V ++ (narrow 0).raw (V.length+2) (V.length+3) (n+1) := by
    rw [pk,raw_drop _ (by change 1 < V.length+1;omega) (by omega) (by simp [after]),trunk_eq];rfl
  have r : (layer V).dropLast = trunk V := by rw [layer_trunk,List.dropLast_concat]
  have e : (layer V).length-1 = (trunk V).length := by rw [←List.length_dropLast,r]
  rw [expand_op (layer_cut V),expand,d,r,e,List.drop_left]
  exact fit_scan (w:=narrow 0) (road v) (by rw [trunk_len]) _ _

theorem layer_eq (v : 0 < V.length) (p : Path IBLP.D (layer V)) :
    R (layer V) = ⨆ n : ℕ, R (trunk V ++ (narrow 0).fitted (V.length+2) (V.length+3) [V.length+1] (n+1)) := by
  rw [expand_lim (sound030.ofPath p) (layer_cut _)]
  exact iSup_congr fun n => congrArg IBLP.Shift.R (layer_op v n)

theorem layer_head (v : 0 < V.length) : top V <+: op (layer V) 2 := by
  have a : member (V.length+3) (quad 0 1 (V.length+2) (V.length+3)) [V.length+1] 0 =
      ⟨3,[0,1,V.length+1,V.length+2,V.length+3],[]⟩ := by
    change Line.mk 3 (ordered [0,1,V.length+2,V.length+3,V.length+1]) [] = _
    congr 1
    apply orderedUnique
    · exact List.Perm.cons 0 (List.Perm.cons 1
        (List.perm_append_comm (l₁:=[V.length+2,V.length+3]) (l₂:=[V.length+1])))
    simp;omega
  rw [top,trunk_len,show (floor V).length = V.length+1 by simp [floor,block,Ladder.block],←a,
      layer_op v 0,fitted,fitted,List.append_nil,done,Mode.more,List.append_nil]
  refine ⟨[member (V.length+3) (quad 0 1 (V.length+2) (V.length+3)) [V.length+1] 1],?_⟩
  rw [List.append_assoc];rfl

theorem layer_lower (v : 0 < V.length) (p : Path IBLP.D (layer V)) : gamma (R V) < R (layer V) := by
  have s := sound030.ofPath p
  have u := p.next 2 (s.always 2)
  have q := u.trans (Path.ofPrefix (layer_head v))
  rw [←top_rank v q]
  have e := step_lt s (Y:=op _ 2) ⟨by simp [layer,unitRows],2,rfl⟩
  by_cases b : top V = op (layer V) 2
  · rw [b];exact e
  exact (proper_lt (sound030.ofPath u) (layer_head v) b).trans e

def firstRow : Diagram := [⟨1,[0,1],[]⟩]
def stack (n : ℕ) := series firstRow (unitRows firstRow) n

theorem stack_len (n : ℕ) : (stack n).length = 1+n*3 := by rw [stack,series_len];rfl

theorem stack_next (n : ℕ) : stack (n+1) = layer (stack n) := by
  rw [stack,series,layer]
  congr 1
  simp [TR.tile,stack_len,unitRows,firstRow,pushLine,slide]
  all_goals omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem outer_address : fromLimit 0 [2,1,1,1,1,1,1,1] = latch firstRow (unitRows firstRow) := by
  change run op (fromLimit 0 [2]) (List.replicate 7 1) = _
  rw [from02];cbv

theorem outer_path : Path IBLP.D (latch firstRow (unitRows firstRow)) := by
  rw [←outer_address]
  change Path IBLP.D (run op (fromLimit 0 [2]) (List.replicate 7 1))
  rw [from02];exact below_run Path.belowB _

theorem stack_path (n : ℕ) : Path IBLP.D (stack (n+2)) := by
  have p := outer_path.next (n+2) ((sound030.ofPath outer_path).always _)
  rw [full_latch outer_path] at p;exact p

theorem layer_address : fromLimit 0 [2,1,1,1,1,1,1,1,2] = layer four := by
  change op (fromLimit 0 [2,1,1,1,1,1,1,1]) (0+2) = _
  rw [outer_address,full_latch outer_path]
  exact (stack_next 1).trans (congrArg layer (series_one firstRow (unitRows firstRow)))

theorem outer_eq : R (fromLimit 0 [2,1,1,1,1,1,1,1]) = ⨆ n : ℕ, R (stack (n+2)) := by
  rw [outer_address,limit_latch outer_path];rfl

theorem outer_gap (n : ℕ) : gamma (R (stack (n+1))) < R (stack (n+2)) := by
  have p := stack_path n
  rw [stack_next (n+1)] at p ⊢
  exact layer_lower (by rw [stack_len];omega) p

theorem outer_lt_iff : R (fromLimit 0 [2,1,1,1,1,1,1,1]) < type Before ↔
    ∃ m, ∀ n : ℕ, R (stack (n+2)) < Tower.rank m := by
  rw [outer_eq,show type Before = Tower.delta from native_delta]
  constructor
  · intro h
    obtain ⟨m,l⟩ := Tower.exists_gt h
    exact ⟨m,fun n => (Ordinal.le_iSup (fun j => R (stack (j+2))) n).trans_lt l⟩
  rintro ⟨m,h⟩
  exact (Ordinal.iSup_le_iff.mpr (fun n => (h n).le)).trans_lt (Tower.below m)

theorem outer_eq_iff : R (fromLimit 0 [2,1,1,1,1,1,1,1]) = type Before ↔
    (∀ n : ℕ, ∃ m, R (stack (n+2)) < Tower.rank m) ∧
    (∀ m : ℕ, ∃ n, Tower.rank m < R (stack (n+2))) := by
  rw [outer_eq,show type Before = Tower.delta from native_delta]
  constructor
  · intro h
    refine ⟨fun n => Tower.exists_gt ?_,fun m => Ordinal.lt_iSup_iff.mp ((Tower.below m).trans_eq h.symm)⟩
    have l := (gamma_base _).trans (outer_gap (n+1))
    exact (l.trans_le (Ordinal.le_iSup (fun j => R (stack (j+2))) (n+1))).trans_eq h
  rintro ⟨l,r⟩
  apply le_antisymm
  · apply Ordinal.iSup_le_iff.mpr
    intro n
    obtain ⟨m,h⟩ := l n
    exact (h.trans (Tower.below m)).le
  exact Ordinal.iSup_le_iff.mpr fun m => (Ordinal.lt_iSup_iff.mpr (r m)).le

theorem layer_cut_eq : R (fromLimit 0 [2,1,1,1,1,1,1,1,2]) =
    ⨆ n : ℕ, R (trunk four ++ (narrow 0).fitted 6 7 [5] (n+1)) := by
  have p := stack_path 0
  change Path IBLP.D (stack (1+1)) at p
  rw [stack_next,show stack 1 = four from series_one _ _] at p
  rw [layer_address];exact layer_eq (by decide) p

#print axioms layer_cut_eq
#print axioms outer_eq
#print axioms outer_gap
#print axioms outer_lt_iff
#print axioms outer_eq_iff
end
end OrdinalBridge.TbmsLower.Beyond

namespace OrdinalBridge.TbmsLower.Beyond
open IBLP IBLP.WF030 IBLP.Shift Ordinal TBMS.PTO

theorem strict_window :
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,1,1]) < R (fromLimit 0 [2,1,1,1,1,1,1,1,2,1]) ∧
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,1]) < R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1]) ∧
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1]) < R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1]) ∧
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1]) < type Before ∧ type Before < R (fromLimit 0 [2,2]) :=
  ⟨tbms_window.1,tbms_next_window.1,tbms_cap_window⟩

#print axioms strict_window
end OrdinalBridge.TbmsLower.Beyond
