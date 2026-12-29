import OrdinalBridge.Payments.Bounded
import OrdinalBridge.FairSeed

/-! Keep only the first Down edge exceeding a threshold chosen at the last
recorded position. At epsilon fixed points this has exactly the original rank. -/
set_option autoImplicit false
namespace WeakRelay.LinkFair.Incoming
open OmegaY YNext.TreeBook Ordinal
open OrdinalBridge.FairSeed (two two_bounds two_sup omega_eq_iff)
open IBLP.Shift (R J)
open scoped Ordinal
open Relation (ReflTransGen)
noncomputable section
variable {K k r i M : ℕ} {p : Play K r} {F G : Frame} {X : IBLP.Diagram}

/-- Reachability is recorded so that a genuine source below an original F
can be obtained at any future position, including after a large jump. -/
structure Point (p : Play K r) where
  time : ℕ
  name : ℕ
  table : Frame
  live : p.hold time name table
  reached : ReflTransGen (Down K) table (YNext.TreeBook.initial K r)

def Fire (b a : Point p) := PTO.Fair.Lt K r b.name a.name ∧ Down K b.table a.table

def Small (M : ℕ) (b a : Point p) := Fire b a ∧ b.table.width≤M

/-- The first crossing. All proper intermediate positions use the same
threshold, even when it depends on the whole starting frame. -/
def Exit (q : Frame → ℕ) (b a : Point p) :=
  ∃ t, ReflTransGen (Small (q a.table)) t a ∧ Fire b t ∧ q a.table < b.table.width

variable {a b t : Point p} {q : Frame → ℕ}

theorem point_step (a : Point p) (l : PTO.Fair.Lt K r i a.name) :
    ∃ b : Point p, b.name=i ∧ Fire b a := by
  obtain ⟨m,G,h,d⟩ := p.step a.live l
  exact ⟨⟨m,i,G,h,.head d a.reached⟩,rfl,l,d⟩

def value (a : Point p) := typein (PTO.Fair.Lt K r) a.name

theorem fire_lt (g : Fire b a) : value b<value a := (typein_lt_typein _).mpr g.1

theorem small_le (h : ReflTransGen (Small M) t a) : value t≤value a := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans (fire_lt e.1).le

theorem exit_lt (g : Exit q b a) : value b < value a := by
  obtain ⟨t,h,f,_⟩ := g
  exact (fire_lt f).trans_le (small_le h)

theorem exit_wf (p : Play K r) (q : Frame → ℕ) : WellFounded (Exit (p:=p) q) :=
  (InvImage.wf (fun a : Point p => a.name) (PTO.Fair.wellFounded K r)).mono
    (fun _ _ h => (typein_lt_typein (PTO.Fair.Lt K r)).mp (exit_lt h))

def depth (q : Frame → ℕ) (a : Point p) := ((exit_wf p q).apply a).rank

theorem depth_lt (e : Exit q b a) : depth q b < depth q a :=
  Acc.rank_lt_of_rel ((exit_wf p q).apply a) e

theorem depth_le (q : Frame → ℕ) (a : Point p) : depth q a ≤ value a := by
  induction a using (exit_wf p q).induction with
  | h a ih =>
    rw [depth,Acc.rank_eq,Ordinal.iSup_le_iff]
    exact fun i => Order.succ_le_iff.mpr ((ih _ i.property).trans_lt (exit_lt i.property))

/-- One last incomplete block costs at most the current finite clock. -/
theorem block_bound (q : Frame → ℕ) (a : Point p) :
    value a ≤ ω * depth q a + (clock K (q a.table) a.table : Ordinal) := by
  induction a using (exit_wf p q).induction with
  | h a ih =>
    let M := q a.table
    suffices ∀ t, ReflTransGen (Small M) t a →
        value t ≤ ω * depth q a + (clock K M t.table : Ordinal) from this a .refl
    intro t path
    generalize hc : clock K M t.table = n
    induction n using Nat.strongRecOn generalizing t with
    | ind n f =>
      apply le_of_forall_lt
      intro β l
      obtain ⟨i,rfl⟩ := typein_surj _ (l.trans (typein_lt_type _ t.name))
      obtain ⟨b,eq,e⟩ := point_step t ((typein_lt_typein _).mp l)
      rw [←eq]
      rcases le_or_gt b.table.width M with h|h
      · have u := (down_drop e.2 h).2.trans_eq hc
        have v := f _ u b (.head ⟨e,h⟩ path) rfl
        exact v.trans_lt ((isNormal_add_right _).strictMono (Nat.cast_lt.mpr u))
      have v : Exit q b a := ⟨t,path,e,h⟩
      have z := ih b v
      have d : value b < ω * Order.succ (depth q b) := by
        rw [Ordinal.mul_succ]
        exact z.trans_lt ((isNormal_add_right _).strictMono (natCast_lt_omega0 _))
      have d' := (isNormal_mul_right omega0_pos).monotone (Order.succ_le_iff.mpr (depth_lt v))
      exact (d.trans_le d').trans_le le_self_add

theorem interval (q : Frame → ℕ) (a : Point p) :
    depth q a ≤ value a ∧ value a < ω * Order.succ (depth q a) := by
  refine ⟨depth_le _ _,?_⟩
  rw [Ordinal.mul_succ]
  exact (block_bound q a).trans_lt ((isNormal_add_right _).strictMono (natCast_lt_omega0 _))

theorem fixed_depth (q : Frame → ℕ) (a : Point p) (eq : ω ^ value a = value a) :
    depth q a = value a := by
  have pos : 0 < value a := (opow_pos _ omega0_pos).trans_eq eq
  have l : ω ≤ value a := (opow_one ω).symm.trans_le
    (((isNormal_opow one_lt_omega0).monotone (Order.one_le_iff_ne_zero.mpr pos.ne')).trans_eq eq)
  have id : ω * value a = value a := by
    calc
      _ = ω^ (1:Ordinal) * ω^value a := by rw [opow_one,eq]
      _ = value a := by rw [←opow_add,one_add_of_omega0_le l,eq]
  refine le_antisymm (depth_le _ _) (le_of_not_gt fun h => ?_)
  exact (interval q a).2.not_ge (((isNormal_mul_right omega0_pos).monotone
    (Order.succ_le_iff.mpr h)).trans_eq id)

theorem exists_two (p : Play K r) : ∃ a : Point p, a.name=2 := by
  have h : PTO.Fair.Lt K r 2 1 := ((PTO.Fair.address K r).last 2).resolve_left (by decide)
  obtain ⟨a,w,_⟩ := point_step (⟨0,1,_,p.root,.refl⟩ : Point p) h
  exact ⟨a,w⟩

theorem exact_two {p : Play (k+1) 0} (q : Frame → ℕ) (a : Point p) (h : a.name=2) :
    depth q a = two k := by
  have v : value a=two k := by rw [value,h];rfl
  exact (fixed_depth q a (by rw [v];exact (two_bounds k).2.2.1)).trans v

def game (k : ℕ) := (play (k+1) 0 (Nat.succ_pos _)).some

def origin (k : ℕ) : Point (game k) := (exists_two (game k)).choose

theorem omega_exits (q : Frame → ℕ) : PTO.omegaType = ⨆ k, depth q (origin k) := by
  rw [two_sup]
  exact congrArg iSup (funext fun k => (exact_two q (origin k) (exists_two (game k)).choose_spec).symm)

theorem compare_exits (q : Frame → ℕ) :
    PTO.omegaType = R J ↔ ∀ k, ∃ m, depth q (origin k) < R (IBLP.Shift.F m) := by
  simp_rw [exact_two q (origin _) (exists_two (game _)).choose_spec]
  exact omega_eq_iff

#print axioms exit_wf
#print axioms block_bound
#print axioms interval
#print axioms fixed_depth
#print axioms exact_two
#print axioms omega_exits
#print axioms compare_exits
end
end WeakRelay.LinkFair.Incoming
