import OrdinalBridge.Refresh.Limits

/-! Ignore entire stretches paid out of 030112. Only the first failure of
strict decrease is charged. The price can depend on the full position. -/
set_option autoImplicit false
namespace WeakRelay.LinkFair.Refresh
open OmegaY YNext.TreeBook Incoming Ordinal
open IBLP (Diagram D B)
open IBLP.Shift (R realizes rank_empty)
open OrdinalBridge.FairSeed (two two_bounds two_strict two_sup)
open Relation (ReflTransGen)
open scoped Ordinal
noncomputable section
variable {K r k : ℕ} {p : Play K r} {a b t : Point p} {q : Frame → ℕ}

structure Quota (p : Play K r) where
  price : Point p → Ordinal.{0}
  bound : ∀ a, price a ≤ R B

namespace Quota
variable (c : Quota p)

theorem available (a : Point p) :
    ∃ Y, IBLP.Path B Y ∧ R Y = 1+c.price a :=
  realizes .belowB (((isNormal_add_right 1).monotone (c.bound a)).trans_eq
    (one_add_of_omega0_le B_large))

def localPart (a : Point p) := (c.available a).choose

theorem spec (a : Point p) : IBLP.Path D (c.localPart a) ∧ IBLP.Path D (attach (c.localPart a)) ∧
    c.localPart a ≠ [] ∧ R (c.localPart a) = 1+c.price a := by
  obtain ⟨d,e⟩ := (c.available a).choose_spec
  refine ⟨IBLP.Path.belowB.trans d,start.2.1.trans (lift_path .belowB start.2.1 d),?_,e⟩
  have h : 0 < R (c.localPart a) := (zero_lt_one.trans_le le_self_add).trans_eq e.symm
  intro u
  rw [u,rank_empty] at h
  exact lt_irrefl _ h

def Light (q : Frame → ℕ) (b a : Point p) := Exit q b a ∧ c.price b < c.price a

def Funded (q : Frame → ℕ) (b a : Point p) :=
  Exit q b a ∧ Receipt (c.localPart a) (c.localPart b) b a

theorem balance (q : Frame → ℕ) (b a : Point p) : c.Funded q b a ↔ c.Light q b a := by
  have ⟨pa,ua,_,ea⟩ := c.spec a
  have ⟨pb,_,nb,eb⟩ := c.spec b
  have h : R (c.localPart b) < R (c.localPart a) ↔ c.price b < c.price a := by
    rw [eb,ea];exact (isNormal_add_right 1).strictMono.lt_iff_lt
  exact ⟨fun ⟨e,v⟩ => ⟨e,h.mp (v.local_drop pa pb ua)⟩,
    fun ⟨e,v⟩ => ⟨e,cross pa ua pb nb (h.mpr v) e⟩⟩

theorem travel (h : ReflTransGen (c.Funded q) t a) :
    IBLP.Path (attach B) (attach (c.localPart a)) ∧
    IBLP.Path (attach (c.localPart a)) (attach (c.localPart t)) ∧ depth q t ≤ depth q a := by
  refine ⟨lift_path .belowB start.2.1 (c.available a).choose_spec.1,?_⟩
  induction h with
  | refl => exact ⟨.here _,le_rfl⟩
  | tail _ e ih => exact ⟨e.2.path.1.trans ih.1,ih.2.trans (depth_lt e.1).le⟩

/-- Each edge includes all of its already-paid prefix, and charges one final exit. -/
def Break (q : Frame → ℕ) (b a : Point p) :=
  ∃ t, ReflTransGen (c.Funded q) t a ∧ Exit q b t ∧ c.price t ≤ c.price b

theorem falls (h : c.Break q b a) : depth q b < depth q a := by
  obtain ⟨_,t,e,_⟩ := h
  exact (depth_lt e).trans_le (c.travel t).2.2

theorem wf (q : Frame → ℕ) : WellFounded (c.Break q) :=
  (InvImage.wf (depth (p:=p) q) wellFounded_lt).mono fun _ _ h => c.falls h

def height (q : Frame → ℕ) (a : Point p) := ((c.wf q).apply a).rank

theorem drop (e : c.Break q b a) : c.height q b < c.height q a :=
  Acc.rank_lt_of_rel ((c.wf q).apply a) e

theorem short (q : Frame → ℕ) (a : Point p) : c.height q a ≤ depth q a := by
  induction a using (c.wf q).induction with
  | h a ih =>
    rw [height,Acc.rank_eq,Ordinal.iSup_le_iff]
    exact fun i => Order.succ_le_iff.mpr ((ih _ i.property).trans_lt (c.falls i.property))

theorem long (q : Frame → ℕ) (a : Point p) :
    depth q a ≤ (R B + 1) * c.height q a + c.price a := by
  induction a using (c.wf q).induction with
  | h a ih =>
    suffices ∀ t, ReflTransGen (c.Funded q) t a →
        depth q t ≤ (R B+1) * c.height q a + c.price t from this a .refl
    intro t
    induction t using (exit_wf p q).induction with
    | h t inner =>
      intro path
      rw [depth,Acc.rank_eq,Ordinal.iSup_le_iff]
      rintro ⟨b,e⟩
      apply Order.succ_le_iff.mpr
      change depth q b < _
      rcases lt_or_ge (c.price b) (c.price t) with l|l
      · have f := (c.balance q b t).mpr ⟨e,l⟩
        exact (inner _ e (.head f path)).trans_lt ((isNormal_add_right _).strictMono l)
      have v : c.Break q b a := ⟨t,path,e,l⟩
      have k : depth q b < (R B+1) * Order.succ (c.height q b) := by
        rw [Ordinal.mul_succ]
        exact (ih b v).trans_lt ((isNormal_add_right _).strictMono
          ((c.bound b).trans_lt (Order.lt_succ _)))
      have w := (isNormal_mul_right (Order.bot_lt_succ (R B))).monotone
        (Order.succ_le_iff.mpr (c.drop v))
      exact (k.trans_le w).trans_le le_self_add

theorem exact_height (q : Frame → ℕ) (a : Point p) (large : R B < depth q a)
    (fixed : ω ^ depth q a = depth q a) : c.height q a = depth q a := by
  have s := isPrincipal_add_omega0_opow (depth q a)
  have m := isPrincipal_mul_omega0_opow_opow (depth q a)
  rw [fixed] at s
  rw [fixed,fixed] at m
  apply le_antisymm (c.short q a)
  by_contra! h
  exact (s (m (s large (one_lt_omega0.trans_le (fixed_large fixed))) h)
    ((c.bound a).trans_lt large)).not_ge (c.long q a)

/-- In particular, all exits within one interval of length R(02) are paid.
A charged exit must cross a boundary of such intervals. -/
def remainder (p : Play K r) (q : Frame → ℕ) : Quota p where
  price a := depth q a % R B
  bound _ := (Ordinal.mod_lt _ (omega0_pos.trans_le B_large).ne').le

theorem boundary (e : (remainder p q).Break q b a) :
    depth q b / R B < depth q a / R B := by
  obtain ⟨t,path,h,u⟩ := e
  have f := depth_lt h
  have l := ((remainder p q).travel path).2.2
  have pos := omega0_pos.trans_le B_large
  have small : depth q b / R B < depth q t / R B := by
    by_contra! v
    have m := (isNormal_mul_right pos).monotone v
    have eq := add_le_add m (show depth q t % R B ≤ depth q b % R B from u)
    rw [Ordinal.div_add_mod,Ordinal.div_add_mod] at eq
    exact f.not_ge eq
  refine small.trans_le (le_of_not_gt fun v => ?_)
  have ha : depth q a < R B * Order.succ (depth q a / R B) := by
    rw [Ordinal.mul_succ]
    exact (Ordinal.div_add_mod _ _).symm.trans_lt
      ((isNormal_add_right _).strictMono (Ordinal.mod_lt _ pos.ne'))
  have w := (isNormal_mul_right pos).monotone (Order.succ_le_iff.mpr v)
  exact ha.not_ge (w.trans ((Ordinal.mul_div_le _ _).trans l))

theorem third (q : ℕ → Frame → ℕ) (c : ∀ r, Quota (bandGame 1 r)) :
    PTO.b 3 = ⨆ r, (c r).height (q r) (Incoming.zero 1 r) := by
  rw [seed_exits q 1]
  apply iSup_congr
  intro r
  exact ((c r).exact_height _ _ (by rw [zero_depth];exact B_gamma r)
    (by rw [zero_depth];exact PTO.Fair.gamma_fixed 1 r)).symm

theorem higher (q : Frame → ℕ) (k : ℕ) (c : Quota (game (k+1))) :
    c.height q (origin (k+1)) = two (k+1) := by
  have v := exact_two q (origin (k+1)) (exists_two (game (k+1))).choose_spec
  exact (c.exact_height _ _ (by rw [v];exact B_two.trans_le (two_strict.monotone (by omega)))
    (by rw [v];exact (two_bounds _).2.2.1)).trans v

theorem omega (q : Frame → ℕ) (c : ∀ k, Quota (game (k+1))) :
    PTO.omegaType = ⨆ k, (c k).height q (origin (k+1)) := by
  simp_rw [higher]
  rw [two_sup]
  exact le_antisymm (Ordinal.iSup_le_iff.mpr fun i =>
    (two_strict (Nat.lt_succ_self i)).le.trans (Ordinal.le_iSup (fun k => two (k+1)) i))
    (Ordinal.iSup_le_iff.mpr fun i => Ordinal.le_iSup two (i+1))

#print axioms balance
#print axioms travel
#print axioms short
#print axioms long
#print axioms exact_height
#print axioms boundary
#print axioms third
#print axioms higher
#print axioms omega
end Quota
end
end WeakRelay.LinkFair.Refresh
