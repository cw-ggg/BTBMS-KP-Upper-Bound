import R5KDynamicGridForce
import R5KNextFixedLimit
import R5KNextTests

/-! 按真实字母域与保留前缀读出幂。极限由同一个上键承接各支。 -/
set_option autoImplicit false
noncomputable section
namespace R5KDynamicGrid
open R5KLowerGap R5KWorlds R5KVarySeed.Game R5KFixedTests BTBMS
open R5KFairCompile (OrderD)
open R5KNextFixed (Flex Family Ready fixed limitZ Z)
open R5KNextFixed.Trace (singleValue entry bound single base fullPath cofinal)
open R5KFairCheckpoint (sourceAt)
open R5KFairBoundary (peak)
open OmegaY.PTO.Gap Ordinal
variable {k t b n m : ℕ} {p q : Key} {P : Family k} {o : OrderD} {α β : O} {μ ν : ℕ → O}

theorem flexPower (o : OrderD) (g : Flex P β) (r : Ready P t p q) (pt : 0 < t)
    (cap : J 16 < p) (h : Force p α) (pos : 1 < α) : Force q (α ^ (omega0 ^ β)) := by
  have valid {X : Family k} {u : Key} (a : Ready X t p u) : p ≤ u ∧ Valid u := by
    obtain ⟨l,c⟩ := a.valid pt ((prices.monotone (Nat.zero_le _)).trans h.floor)
    exact ⟨l,c,h.floor.trans l⟩
  induction g generalizing q with
  | zero => simpa only [opow_zero,opow_one] using transport h (valid r).2 (valid r).1
  | up s _ ih =>
    obtain ⟨u,l,v⟩ := r.save pt s
    rw [opow_succ,opow_mul]
    exact power o (cap.trans_le (valid v).1) l (valid r).2
      (one_lt_opow.mpr ⟨pos,(opow_pos _ omega0_pos).ne'⟩) (ih v)
  | via s _ ih =>
    obtain ⟨u,l,v⟩ := r.move pt s
    exact transport (ih v) (valid r).2 l
  | lim l f cf _ ih =>
    refine ⟨(valid r).2,?_⟩
    intro B o' ρ Q s d earn u bad
    apply le_of_not_gt
    intro low
    have norm := ((isNormal_add_right d).comp (isNormal_opow pos)).comp
      (isNormal_opow one_lt_omega0)
    obtain ⟨a,v,z⟩ := (norm.lt_iff_exists_lt l).mp low
    obtain ⟨j,w⟩ := cf a v
    exact (z.trans (norm.strictMono w)).not_ge ((ih j r).add earn u bad)

theorem step (o : OrderD) (cap : 17 ≤ b) (h : Force (J b) α) (pos : 1 < α) :
    Force (J (b+1)) (α ^ singleValue) := by
  have a := flexPower o (single 0) (fullPath b 1) (Nat.succ_pos _) (prices cap) h pos
  rwa [singleValue,fixed] at a

theorem steps (o : OrderD) (cap : 17 ≤ b) (h : Force (J b) α) (pos : 1 < α) (n : ℕ) :
    Force (J (b+(n+2))) (α ^ entry n) := by
  have a := flexPower o (base n 0) (fullPath b (n+2)) (Nat.succ_pos _) (prices cap) h pos
  rwa [entry,fixed] at a

/-- 固定良序下可直接从三方失败得到每一档的同档强制。 -/
theorem atPrice (a : Boundary o μ ν) (h : 2 ≤ n) : Force (J (15+n)) (ν n) :=
  (exactFloor (o:=o) (by omega)).mp fun P j => (a.dyn.law n P j).mp

theorem limitPrice (a : Boundary o μ ν) (h : Force (J (15+n)) α) : α ≤ ν n := by
  obtain ⟨Q,i,_,e⟩ := sourceAt ((a.dyn.strict n).trans a.low)
  exact (floor h ((a.dyn.law n Q i).mpr e.ge)).trans_eq e

theorem mono (a : Boundary o μ ν) (h : m ≤ n) : ν m ≤ ν n := by
  obtain ⟨Q,i,_,e⟩ := sourceAt ((a.dyn.strict n).trans a.low)
  exact ((a.dyn.law m Q i).mp (((a.dyn.law n Q i).mpr e.ge).lower (by omega))).trans_eq e

theorem large (a : Boundary o μ ν) (h : 1 ≤ n) : 1 < ν n := by
  have u : 1 < singleValue := (R5KVarySeed.Fixed.large.trans zetaCap).trans
    ((Next.oldSmall.trans Next.three).trans R5KNextFixed.Trace.big)
  exact u.trans_le ((limitPrice a (n:=1) R5KNextFixed.Trace.force16).trans (mono a h))

theorem fixedPrice (a : Boundary o μ ν) (l : 2 ≤ m) (h : m < n) : ν m * ν n = ν n := by
  refine le_antisymm ?_ (by simpa using mul_le_mul_left (large a (n:=m) (by omega)).le (ν n))
  apply limitPrice a
  exact toForce (o:=o) (rung (by omega)) (prices (by omega)) (product
    (prices (by omega : 16 < 15+m)) (prices (by omega)) (legalJ _) (a.dyn.pos _)
    (ofForce (atPrice a (by omega))) (ofForce (atPrice a l)))

theorem jump (a : Boundary o μ ν) (h : 2 ≤ n) : ν n ^ singleValue ≤ ν (n+1) :=
  limitPrice a (step o (by omega : 17 ≤ 15+n) (atPrice a h) (large a (by omega)))

theorem jumps (a : Boundary o μ ν) (h : 2 ≤ m) (n : ℕ) : ν m ^ entry n ≤ ν (m+(n+2)) := by
  apply limitPrice a
  rw [← Nat.add_assoc]
  exact steps o (by omega) (atPrice a h) (large a (by omega)) n

theorem above (a : Boundary o μ ν) : bound ≤ peak ν := by
  by_contra! l
  obtain ⟨n,t⟩ := cofinal l
  exact t.not_ge ((limitPrice a (R5KNextFixed.Trace.stageForce n)).trans (a.dyn.strict _).le)

theorem growth (a : Boundary o μ ν) (l : α < peak ν) : α ^ bound ≤ peak ν := by
  obtain ⟨k,u⟩ := Ordinal.lt_iSup_iff.mp l
  have p := large a (n:=k+2) (by omega)
  apply (opow_le_opow_left _ (u.le.trans (mono a (Nat.le_add_right k 2)))).trans
  by_contra! low
  obtain ⟨x,t,b⟩ := ((isNormal_opow p).lt_iff_exists_lt
    (show Order.IsSuccLimit bound from limitZ _)).mp low
  obtain ⟨n,v⟩ := cofinal t
  exact (b.trans ((isNormal_opow p).strictMono v)).not_ge
    ((jumps a (m:=k+2) (by omega) n).trans (a.dyn.strict _).le)

#print axioms flexPower
#print axioms fixedPrice
#print axioms jump
#print axioms growth
end R5KDynamicGrid
