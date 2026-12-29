import OrdinalBridge.TbmsLower

/-! Closure under the binary Veblen hierarchy via guards at different levels. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower
open Ordinal TBMS.PTO
open scoped Ordinal
noncomputable section

/-- The recursion for `Ordinal.veblenWith (ω ^ ·)`, specialized to universe zero.
The upstream dependency cache contains `FixedPoint` but omits `Veblen`. -/
def phi (θ : Ordinal.{0}) : Ordinal.{0} → Ordinal.{0} :=
  if θ = 0 then (fun a => ω ^ a) else derivFamily fun (⟨u,_⟩ : Set.Iio θ) => phi u
termination_by θ

variable {θ a b : Ordinal.{0}}

abbrev lower (θ : Ordinal.{0}) (u : Set.Iio θ) := phi u.val

theorem phi_pos_eq (p : θ ≠ 0) : phi θ = derivFamily (lower θ) := by
  rw [phi,if_neg p]

theorem phi_approx (p : θ ≠ 0) (h : b < phi θ a) :
    ∃ (c : Ordinal.{0}) (l : List (Set.Iio θ)), b < l.foldr (lower θ) c ∧
      (c = 0 ∨ ∃ r < a, c = phi θ r + 1) := by
  rw [phi_pos_eq p] at h ⊢
  induction a using Ordinal.limitRecOn with
  | zero =>
    rw [derivFamily_zero,lt_nfpFamily_iff] at h
    obtain ⟨l,hl⟩ := h
    exact ⟨_,l,hl,.inl rfl⟩
  | add_one a _ =>
    rw [derivFamily_add_one,lt_nfpFamily_iff] at h
    obtain ⟨l,hl⟩ := h
    exact ⟨_,l,hl,.inr ⟨a,Order.lt_succ _,rfl⟩⟩
  | limit a ha ih =>
    rw [derivFamily_limit _ ha,Ordinal.lt_iSup_iff] at h
    obtain ⟨u,hu⟩ := h
    obtain ⟨c,l,hl,hc⟩ := ih _ u.property hu
    refine ⟨c,l,hl,hc.imp_right ?_⟩
    rintro ⟨r,hr,v⟩
    exact ⟨r,hr.trans u.property,v⟩

section Graph
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  (W : Static L ((· < ·) : X → X → Prop)) {k j q : ℕ} {S : Finset X}
  {C : Front X} {x y z : X}

def point (x : X) : Front X := ⟨{x},{x},le_rfl⟩

theorem point_iff : Fits W k (point x) y ↔ W.edge k x y := by
  simp [Fits,point]
  exact fun e => W.valid e

variable [IsWellOrder ℕ L]

/-- Level zero uses the same guard. At a positive Veblen level we reserve
an interval of length `ω ^ θ` between the two guards. -/
def Span (L : ℕ → ℕ → Prop) [IsWellOrder ℕ L] (k q : ℕ) (θ : Ordinal.{0}) :=
  if θ = 0 then k = q else typein L k + ω ^ θ ≤ typein L q

def Boost (θ : Ordinal.{0}) : Prop := ∀ {k q}, Span L k q θ →
  ∀ {S : Finset X} {a : Ordinal.{0}} {x : X}, Strong W q S (a + 1) →
    (∀ t ∈ S, W.edge q x t) → Strong W k (insert x S) (phi θ a)

/-- With `x` and `z` fixed, every allowable guard level and every prefix
admits the indicated strength, including a spare successor. -/
def Supply (q : ℕ) (x z : X) (θ a : Ordinal.{0}) :=
  ∀ k, typein L k + ω ^ θ ≤ typein L q → ∀ C, Fits W k C x →
    ∃ S, All W k C S ∧ Below S z ∧ Strong W k S (a + 1)

variable {W}

theorem earlier (l : typein L k + ω ^ θ ≤ typein L q) : L k q :=
  (typein_lt_typein L).mp ((lt_add_of_pos_right _ (opow_pos θ omega0_pos)).trans_le l)

theorem interval (l : typein L k + ω ^ θ ≤ typein L q) (b : Set.Iio θ) :
    ∃ j, Span L k j b.val ∧ typein L j + ω ^ θ ≤ typein L q := by
  by_cases p : b.val = 0
  · exact ⟨k,by simp [Span,p],l⟩
  have lt := (isNormal_opow one_lt_omega0).strictMono b.property
  obtain ⟨j,hj⟩ := typein_surj L (((add_lt_add_iff_left (typein L k)).mpr lt).trans_le
    (l.trans (typein_lt_type _ _).le))
  refine ⟨j,by simp [Span,p,hj],?_⟩
  rw [hj,add_assoc,add_omega0_opow lt]
  exact l

omit [IsWellOrder ℕ L] in
/-- Copy the whole diagram under its first point and append that point.
This gains the successor needed as input to the next guard. -/
theorem more (h : Strong W k S a) (m : x ∈ S) (e : W.edge q x z)
    (g : All W k C S) (b : Below S z) (lo : ∀ t ∈ S, x ≤ t) :
    ∃ T, All W k C T ∧ Below T z ∧ Strong W k T (a + 1) := by
  obtain ⟨U,v,u,s⟩ := h.many e m g b lo 1
  rw [Nat.cast_one,mul_one] at s
  exact ⟨U ∪ {x},Finset.forall_mem_union.mpr ⟨v,by simpa using g _ m⟩,
    Finset.forall_mem_union.mpr ⟨fun t ht => (u _ ht).trans (W.valid e),by simpa using W.valid e⟩,
    s.add .one (by simpa using u)⟩

theorem Supply.apply {β : Set.Iio θ} (h : Supply W q x z θ a)
    (e : W.edge q x z) (f : Boost W β.val) : Supply W q x z θ (lower θ β a) := by
  intro k l C g
  obtain ⟨j,jk,jq⟩ := interval l β
  have u := earlier jq
  obtain ⟨v,r,vx⟩ := send e u g
  obtain ⟨S,d,b,s⟩ := h j jq (point v) ((point_iff W).mpr vx)
  have w (t) (ht : t ∈ S) := (point_iff W).mp (d t ht)
  have H := f jk s w
  have edges (t) (ht : t ∈ S) : W.edge k v t := by
    unfold Span at jk
    split at jk
    · subst k; exact w _ ht
    exact W.weaken (w _ ht) (earlier jk)
  exact more H (Finset.mem_insert_self ..) (W.trans vx (W.weaken e u))
    ((Finset.forall_mem_insert _ _ _).mpr ⟨r,fun t ht => r.next (edges t ht)⟩)
    ((Finset.forall_mem_insert _ _ _).mpr ⟨(W.valid vx).trans (W.valid e),b⟩)
    ((Finset.forall_mem_insert _ _ _).mpr ⟨le_rfl,fun t ht => le_of_lt (W.valid (w t ht))⟩)

theorem Supply.fold (h : Supply W q x z θ a) (e : W.edge q x z)
    (f : ∀ β < θ, Boost W β) (l : List (Set.Iio θ)) :
    Supply W q x z θ (l.foldr (lower θ) a) := by
  induction l with
  | nil => exact h
  | cons β l ih => exact ih.apply e (f _ β.property)

theorem Supply.start (e : W.edge q x z) : Supply W q x z θ 0 := by
  intro k _ C g
  exact ⟨{x},by simpa [All],by simpa [Below] using W.valid e,by rw [zero_add]; exact .one⟩

theorem Supply.succ (e : W.edge q x z) (d : ∀ t ∈ S, W.edge q x t) (b : Below S z)
    (h : ∀ k, typein L k + ω ^ θ ≤ typein L q → Strong W k (insert x S) a) :
    Supply W q x z θ (a + 1) := by
  intro k l C g
  have u := earlier l
  obtain ⟨T,v,t,s⟩ := (h k l).many e (Finset.mem_insert_self ..)
    ((Finset.forall_mem_insert _ _ _).mpr ⟨g,fun w hw => g.next (W.weaken (d w hw) u)⟩)
    ((Finset.forall_mem_insert _ _ _).mpr ⟨W.valid e,b⟩)
    ((Finset.forall_mem_insert _ _ _).mpr ⟨le_rfl,fun w hw => le_of_lt (W.valid (d w hw))⟩) 1
  rw [Nat.cast_one,mul_one] at s
  obtain ⟨w,r,wx⟩ := send e u (Fits.more.mpr ⟨g,t⟩)
  obtain ⟨p,tw⟩ := Fits.more.mp r
  have s' := s.add (Strong.one (x:=w)) (by simpa using tw)
  have b' : Below (T ∪ {w}) x := Finset.forall_mem_union.mpr ⟨t,by simpa using W.valid wx⟩
  refine ⟨T ∪ {w} ∪ {x},?_,?_,s'.add .one (by simpa using b')⟩
  · simp only [All,Finset.forall_mem_union]
    exact ⟨⟨v,by simpa⟩,by simpa⟩
  exact Finset.forall_mem_union.mpr ⟨fun y hy => (b' _ hy).trans (W.valid e),by simpa using W.valid e⟩

/-- A strictly higher guard simulates finite compositions of all the lower
functions. Taking the common fixed point gives the next Veblen function. -/
theorem boost (W : Static L ((· < ·) : X → X → Prop)) (θ : Ordinal.{0}) : Boost W θ := by
  induction θ using WellFoundedLT.induction with
  | ind θ prev =>
    intro k q l S a x s e
    by_cases p : θ = 0
    · simp [Span,p] at l
      subst k
      rw [phi,if_pos p]
      exact (s.down (Order.lt_succ a).le).power e
    rw [Span,if_neg p] at l
    induction a using WellFoundedLT.induction generalizing k S x with
    | ind a ih =>
      rw [Strong] at s ⊢
      obtain ⟨J,d⟩ := s
      refine ⟨insert q J,fun f c C g b hb => ?_⟩
      rw [Finset.image_insert] at g ⊢
      have gx := g _ (Finset.mem_insert_self ..)
      have good : All W q (point (f x)) (S.image f) := by
        intro y hy
        obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
        exact (point_iff W).mpr (c.keep _ (Finset.mem_insert_self ..) _
          (Finset.mem_insert_self ..) _ (Finset.mem_insert_of_mem ht) (e t ht))
      obtain ⟨a',w,hw,base⟩ := phi_approx p hb
      have start : ∃ r < a + 1, a' = 0 ∨ ∃ u < a, r = u + 1 ∧ a' = phi θ u + 1 := by
        rcases base with h|⟨u,hu,h⟩
        · exact ⟨0,bot_le.trans_lt (Order.lt_succ a),.inl h⟩
        exact ⟨u+1,Order.succ_lt_succ hu,.inr ⟨u,hu,rfl,h⟩⟩
      obtain ⟨r,hr,base'⟩ := start
      obtain ⟨z,⟨y,hy,zy⟩,v,U,u,bz,sU⟩ := d f (c.restrict (Finset.subset_insert ..)
        (Finset.subset_insert ..)) _ good r hr
      have ez := (point_iff W).mp v
      have eu := fun t ht => (point_iff W).mp (u t ht)
      have supply : Supply W q (f x) z θ a' := by
        rcases base' with h|⟨t,ht,rfl,h⟩
        · rw [h]; exact Supply.start ez
        rw [h]
        exact Supply.succ ez eu bz (fun j hj => ih t ht hj sU eu)
      obtain ⟨T,t,bt,sT⟩ := supply.fold ez prev w k l C gx
      exact ⟨z,⟨y,Finset.mem_insert_of_mem hy,zy⟩,gx.next (W.weaken ez (earlier l)),
        T,t,bt,sT.down (hw.trans (Order.lt_succ _)).le⟩

/-- For an arbitrary base guard level, edge strength dominates the distance
from this level. Two lower senders lie strictly below the left endpoint. -/
theorem edge_height (ha : typein L k + a ≤ typein L q) (e : W.edge q x y) :
    Strong W k {x,y} a := by
  induction a using WellFoundedLT.induction generalizing q x y with
  | ind a ih =>
    rw [Strong]
    refine ⟨{q},fun f c C g b hb => ?_⟩
    have lt := ((add_lt_add_iff_left (typein L k)).mpr hb).trans_le ha
    obtain ⟨j,hj⟩ := typein_surj L (lt.trans (typein_lt_type _ _))
    have jq := (typein_lt_typein L).mp (hj.trans_lt lt)
    have e' := c.keep q (by simp) x (by simp) y (by simp) e
    have m : f x ∈ ({x,y} : Finset X).image f := by simp
    obtain ⟨u,p,ux⟩ := send e' jq (g _ m)
    obtain ⟨v,uv,vx⟩ := split e' jq ux
    have kj : typein L k ≤ typein L j := hj.symm ▸ le_self_add
    have kv : W.edge k u v := by
      rcases kj.eq_or_lt with h|h
      · exact (typein L).injective h ▸ uv
      exact W.weaken uv ((typein_lt_typein L).mp h)
    exact ⟨f x,⟨_,m,le_rfl⟩,g _ m,{u,v},by simp [All,p,p.next kv],
      by simp [Below,W.valid ux,W.valid vx],ih b hb hj.ge uv⟩

end Graph

open Tower

/-- The epsilon closure established in `TbmsLower` also supplies all the
level intervals needed to interpret Veblen functions below TBMS. -/
theorem static_phi {X : Type} {R : X → X → Prop} [w : IsWellOrder X R]
    {L : ℕ → ℕ → Prop} [IsWellOrder ℕ L] (W : Static L R)
    (hθ : θ ≠ 0) (h : ω ^ θ + (a + 1) + 1 < type L) : phi θ a ≤ type R := by
  obtain ⟨r,hr⟩ := typein_surj L h
  have m : ω ^ θ + (a + 1) < typein L r := (Order.lt_succ _).trans_eq hr.symm
  obtain ⟨j,hj⟩ := typein_surj L (m.trans (typein_lt_type _ _))
  have l : ω ^ θ < typein L j := (lt_add_of_pos_right _ (Order.bot_lt_succ a)).trans_eq hj.symm
  obtain ⟨q,hq⟩ := typein_surj L (l.trans (typein_lt_type _ _))
  obtain ⟨k,hk⟩ := typein_surj L (show 0 < type L from bot_le.trans_lt h)
  have sp : Span L k q θ := by simp [Span,hθ,hq,hk]
  have jr := (typein_lt_typein L).mp (hj.trans_lt m)
  have qj := (typein_lt_typein L).mp (hq.trans_lt l)
  letI o := IsWellOrder.linearOrder R
  letI wf : WellFoundedLT X := ⟨w.wf⟩
  let D : Front X := ⟨∅,∅,le_rfl⟩
  have g : Fits W k D W.p := by simp [Fits,D]
  obtain ⟨u,_,up⟩ := send (W.initial r) jr g
  obtain ⟨v,uv,vp⟩ := split (W.initial r) jr up
  have seed := edge_height (W:=W) (k:=q) (a:=a+1) (by rw [hj,hq]) vp
  have s := boost W θ sp (x:=u) seed (by simp [W.weaken uv qj,W.weaken up qj])
  exact s.bound (C:=D) (by simp [All,Fits,D]) (fun _ _ => typein_lt_type R _)

theorem phi_lt_delta (hθ : θ < delta) (ha : a < delta) : phi θ a < delta := by
  have p {u : Ordinal.{0}} (h : u < delta) : ω ^ u < delta :=
    ((isNormal_opow one_lt_omega0).strictMono h).trans_eq Tower.fixed
  by_cases z : θ = 0
  · rw [phi,if_pos z]; exact p ha
  have o := one_lt_omega0.trans Tower.omega_lt
  have m := delta_add (delta_add (p hθ) (delta_add ha o)) o
  obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp (show _ < ⨆ n, Tower.rank n from m)
  letI : IsWellOrder ℕ (Fair.Lt (Tower.rel n)) := Tower.wo (n+1)
  exact (static_phi (Fair.witness (Tower.rel n)) z hn).trans_lt (Tower.below (n+1))

theorem phi_normal (θ : Ordinal.{0}) : Order.IsNormal (phi θ) := by
  rw [phi]
  split
  · exact isNormal_opow one_lt_omega0
  exact isNormal_derivFamily _

theorem phi_fp (h : b < θ) : phi b (phi θ a) = phi θ a := by
  rw [phi_pos_eq h.ne_bot]
  exact derivFamily_fp (f:=lower θ) (i:=⟨b,h⟩) (phi_normal b) _

theorem phi_positive (θ a : Ordinal.{0}) : 0 < phi θ a := by
  rcases eq_or_ne θ 0 with rfl|p
  · rw [phi,if_pos rfl]; exact opow_pos _ omega0_pos
  have e := phi_fp (a:=a) (show 0 < θ from bot_lt_iff_ne_bot.mpr p)
  rw [phi,if_pos rfl] at e
  exact (opow_pos _ omega0_pos).trans_eq e

theorem diagonal_strict : StrictMono (fun θ => phi θ 0) := by
  intro u v h
  exact ((phi_normal _).strictMono (phi_positive v 0)).trans_eq (phi_fp h)

theorem tbms_veblen_closed (hθ : θ < type Before) (ha : a < type Before) :
    phi θ a < type Before := by
  exact (phi_lt_delta (hθ.trans_eq native_delta) (ha.trans_eq native_delta)).trans_eq native_delta.symm

theorem tbms_veblen_fixed (hθ : θ < type Before) : phi θ (type Before) = type Before := by
  change phi θ tbmsType = tbmsType
  rw [native_delta]
  have h := hθ.trans_eq native_delta
  apply le_antisymm _ (phi_normal θ).strictMono.le_apply
  have e : phi θ delta = ⨆ n, phi θ (Tower.rank n) :=
    (phi_normal θ).map_iSup bddAbove_of_small
  rw [e,Ordinal.iSup_le_iff]
  exact fun n => (phi_lt_delta h (Tower.below n)).le

theorem tbms_diagonal : phi (type Before) 0 = type Before := by
  apply le_antisymm _ diagonal_strict.le_apply
  have p : type Before ≠ 0 := strict_bounds.1.ne_bot
  rw [phi_pos_eq p,derivFamily_zero]
  exact nfpFamily_le_fp (fun i => (phi_normal _).monotone) bot_le
    (fun i => (tbms_veblen_fixed i.property).le)

theorem phi_one : phi 1 = eps := by
  rw [phi_pos_eq one_ne_zero,derivFamily_eq_enumOrd (f:=lower 1) (fun i => phi_normal i),
    eps,deriv_eq_enumOrd (isNormal_opow one_lt_omega0)]
  congr 1
  ext x
  rw [Set.mem_iInter]
  have e (i : Set.Iio (1 : Ordinal.{0})) : lower 1 i = (fun a => ω ^ a) := by
    rw [lower,Order.lt_one_iff.mp (show i.val < 1 from i.property),phi,if_pos rfl]
  exact ⟨fun h => by simpa only [e] using h ⟨0,show (0 : Ordinal.{0}) < 1 from zero_lt_one⟩,fun h i => by rw [e];exact h⟩

/-- Strict closure under the next fixed point of the epsilon enumeration. -/
theorem zetaNext_lt_tbms (ha : a < type Before) :
    nfp eps (Order.succ a) < type Before := by
  have o : (1 : Ordinal) < delta := one_lt_omega0.trans Tower.omega_lt
  have s := delta_add (ha.trans_eq native_delta) o
  have p : (1 : Ordinal.{0}) < 1 + 1 := Order.lt_succ _
  have u := phi_lt_delta (delta_add o o) s
  have f := phi_fp (a:=a+1) p
  rw [phi_one] at f
  exact (nfp_le_fp (isNormal_deriv _).monotone
    (show Order.succ a ≤ phi (1+1) (a+1) from (phi_normal _).strictMono.le_apply) f.le).trans_lt
      (u.trans_eq native_delta.symm)

#print axioms tbms_veblen_closed
#print axioms tbms_veblen_fixed
#print axioms tbms_diagonal
#print axioms zetaNext_lt_tbms
end
end OrdinalBridge.TbmsLower
