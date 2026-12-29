import R5KFixedTests
import R5KNextFixedLevels
set_option autoImplicit false
noncomputable section
namespace R5KFixedTests.Next
open Ordinal OmegaY.PTO.Gap
open R5KVarySeed.Game (O Force scriptAt Bad Earn)
open R5KLowerGap (J top tip rho)
open R5KWorlds (rank)
open R5KFairCompile (OrderD)
open R5KFairBoundary (Dom PairAt peak)
open R5KLowerRestart.FairRun (graph order)
open R5KIndexedHost (RealSource levelLt lowerZeta)
open R5KFairCheckpoint (upper target sourceAt)
open R5KVarySeed.Fixed (cap)
open R5KNextFixed (Z normalZ stage stageLt cofinal stageForce force16 surpass)
open OneY.PairPTO (alpha)
variable {o : OrderD} {P Q : Declared.Order} {i : Dom P} {x : O} {m : ℕ} {μ ν : ℕ → O}

theorem oldSmall : cap < Z 3 := surpass.trans_le (normalZ.strictMono.monotone (by simp))

theorem three : Z 3 < Z 4 := normalZ.strictMono (by rw [R5KNextFixed.four]; exact Order.lt_succ _)

theorem fourLt : Z 4 < alpha := levelLt 2 (by simpa using (natCast_lt_omega0 4).trans R5KIndexedHost.omegaLt)

theorem high : upper < Z 3 := (lowerZeta.trans zetaCap).trans oldSmall

theorem oldPoint (c : Cut P Q i cap) (o : OrderD) :
    ¬Dynamic o 16 P i.val ∧ (∀ j, ¬Dynamic o 16 Q j) ∧ graph.Script o Q := by
  letI := Q.full.wo
  exact ⟨fun d => (c.atFull.trans_lt oldSmall).not_ge (floor force16 d),
    fun j d => ((typein_lt_type Q.full.lt j).trans_eq c.full).not_ge
      (oldSmall.le.trans (floor force16 d)),scriptAt force16 (c.full.le.trans oldSmall.le) o⟩

theorem oldOpen (h : Host P) (c : Cut P Q i cap) (o : OrderD) :
    Joint o cap ∧ ∀ x < cap * cap, OpenAt o x := by
  have d := (oldPoint c o).1
  have r := ((dynamicGap h c o).resolve_left (fun p => d (p.1 16))).2
  exact ⟨.inr (r _ squareRange.1),r⟩

theorem above (n : ℕ) : Z 3 < stage n := by
  apply (Order.lt_succ _).trans_le
  exact (R5KVarySeed.Strip.normalE.strictMono.iterate (n+1)).id_le _

theorem finite (h : Host P) (f : Force (J m) x) (l : Z 3 ≤ x) (u : x < Z 4) :
    ∃ i Q, Cut P Q i x ∧ (∀ o : OrderD, (∀ j, ¬Dynamic o m Q j) ∧ graph.Script o Q) ∧
      ∃ n, ∀ o : OrderD, ¬Dynamic o (15+(2+(n+1))) P i.val := by
  obtain ⟨i,Q,c⟩ := h.2.2.2 x (high.le.trans l) (u.trans fourLt)
  obtain ⟨n,w⟩ := cofinal u
  letI := Q.full.wo
  exact ⟨i,Q,c,fun o => ⟨fun j d => ((typein_lt_type Q.full.lt j).trans_eq c.full).not_ge
    (floor f d),scriptAt f c.full.le o⟩,n,fun _ d =>
      (c.atFull.trans_lt w).not_ge (floor (stageForce n) d)⟩

theorem atThree (h : Host P) : ∃ i Q, Cut P Q i (Z 3) ∧
    ∀ o : OrderD, (∀ j, ¬Dynamic o 16 Q j) ∧ graph.Script o Q := by
  obtain ⟨i,Q,c,t,_⟩ := finite h force16 le_rfl three
  exact ⟨i,Q,c,t⟩

theorem atStage (h : Host P) (n : ℕ) : ∃ i Q, Cut P Q i (stage n) ∧
    ∀ o : OrderD, (∀ j, ¬Dynamic o (15+(2+(n+1))) Q j) ∧ graph.Script o Q := by
  obtain ⟨i,Q,c,t,_⟩ := finite h (stageForce n) (above n).le (stageLt n)
  exact ⟨i,Q,c,t⟩

theorem endpoint (h : Host P) : ∃ i Q, Cut P Q i (Z 4) ∧
    (∀ x < Z 4, ∃ j n, rank Q j = x ∧ x < stage n ∧ ∀ o, ¬Dynamic o (15+(2+(n+1))) Q j) ∧
    (∀ j, ∃ n, ∀ o, ¬Dynamic o (15+(2+(n+1))) Q j) ∧
    ∀ o j B ρ, ¬Bad B o ρ Q j [top] := by
  obtain ⟨i,Q,c⟩ := h.2.2.2 _ (high.trans three).le fourLt
  letI := Q.full.wo
  have lt (j : ℕ) : rank Q j < Z 4 := (typein_lt_type Q.full.lt j).trans_eq c.full
  refine ⟨i,Q,c,?_,?_,?_⟩
  · intro x l
    obtain ⟨j,e⟩ := c.points x l
    obtain ⟨n,t⟩ := cofinal l
    exact ⟨j,n,e,t,fun _ d => (e.trans_lt t).not_ge (floor (stageForce n) d)⟩
  · intro j
    obtain ⟨n,t⟩ := cofinal (lt j)
    exact ⟨n,fun _ d => t.not_ge (floor (stageForce n) d)⟩
  intro o j B ρ bad
  have low : Earn B o ρ Q [] 0 := fun _ _ => bot_le
  exact (lt j).not_ge (by simpa using R5KNextFixed.forceTop.add low j bad)

theorem available (l : x < Z 4) (o : OrderD) : OpenAt o x := by
  obtain ⟨P,p⟩ := host
  obtain ⟨_,Q,c,t,_⟩ := endpoint p
  obtain ⟨j,_,e,_,b⟩ := t x l
  exact e ▸ ofPoint c.source (b o)

theorem endTest (h : Host P) (c : Cut P Q i (Z 4)) :
    (∃ n, ∀ j, ¬(PairAt o n Q j ∧ Dynamic o n Q j)) ↔ ¬Triple o P i.val := by
  rw [uniform_iff ((oldSmall.trans three).le.trans_eq c.original.symm)
    (c.original.trans_lt (fourLt.trans R5KIndexedHost.belowK)),c.original,← c.atFull,
    jointPoint h.2.2.1]

/-- 在动态的任意收费下界上继续按新各档放大。 -/
theorem growth (a : Boundary o μ ν) (l : x < peak ν) : x * Z 4 ≤ peak ν := by
  obtain ⟨b,y,f,k⟩ := ((a.dynamic x).mpr l).bound
  have p : 0 < y := bot_le.trans_lt k
  obtain ⟨Q,j,_,e⟩ := sourceAt a.low
  have pay := (a.dyn.all Q j).mpr e.ge
  apply (mul_le_mul_left k.le _).trans
  by_contra! t
  obtain ⟨u,r,w⟩ := ((isNormal_mul_right p).lt_iff_exists_lt (R5KNextFixed.limitZ 4)).mp t
  obtain ⟨n,s⟩ := cofinal r
  exact (w.trans ((isNormal_mul_right p).strictMono s)).not_ge
    ((floor (R5KNextFixed.stages f p n) (pay _)).trans_eq e)

theorem raise (a : Boundary o μ ν) : Z 4 ≤ peak ν :=
  le_of_not_gt fun t => (lt_irrefl _ ((a.dynamic _).mp (available t o)))

theorem shape (a : Boundary o μ ν) : ∃ ξ : O, 0 < ξ ∧ peak ν = (Z 4) ^ ξ := by
  have p : 0 < Z 4 := (one_pos.trans R5KVarySeed.Fixed.large).trans
    ((zetaCap.trans oldSmall).trans three)
  have eq := R5KNextFixed.fixed 4
  obtain ⟨ξ,l,k⟩ := a.dyn.factor p (eq.le.trans (raise a)) (by rw [eq]; exact fun _ => growth a)
  exact ⟨ξ,l,by rw [k,opow_mul,eq]⟩

theorem joint (a : Boundary o μ ν) :
    cap < Z 4 ∧ Z 4 ≤ delta μ ν ∧ delta μ ν < target ∧
    (∀ x, Joint o x ↔ x < delta μ ν) ∧ ∃ ξ : O, 0 < ξ ∧ peak ν = (Z 4) ^ ξ :=
  ⟨oldSmall.trans three,(raise a).trans (le_max_right ..),a.bounds.2.1,a.joint,shape a⟩

def Criterion (o : OrderD) := ∀ x, Z 4 ≤ x → x < target →
  ∃ Q : Declared.Order, Q.otp = x ∧ RealSource Q ∧
    ∃ n, ∀ j, ¬(PairAt o n Q j ∧ Dynamic o n Q j)

theorem criterion : Cofinal o ↔ Criterion o := by
  constructor
  · intro h x l k
    exact R5KFixedTests.criterion.mp h _ ((oldSmall.trans three).le.trans l) k
  intro h
  by_contra bad
  obtain ⟨μ,ν,a⟩ := obstruction bad
  obtain ⟨Q,e,_,n,t⟩ := h _ (joint a).2.1 a.bounds.2.1
  obtain ⟨j,p⟩ := (a.lasts Q).mpr e.ge n
  exact t j p

theorem compare (ac : Acc BTBMS.Std.lt tip) (h : Criterion (order ac)) : target < rho ac :=
  strict ac (criterion.mpr h)

theorem extend (a : ¬Dynamic o m P i.val) (c : Cut P Q i (Z 4)) {R : Declared.Order}
    (l : R.otp < Z 4 * Z 4) : graph.Script o R := by
  have p : 1 < Z 4 := (R5KVarySeed.Fixed.large.trans zetaCap).trans (oldSmall.trans three)
  have t : Z 4 < Z 4 * Z 4 := by
    simpa using (isNormal_mul_right (one_pos.trans p)).strictMono p
  have u := (R5KFairLevels.padding R).trans_lt (add_lt_add_right l omega0)
  rw [R5KIndexedHost.absorb ((high.trans three).trans t).le] at u
  have f := forcePoint (n:=max m 14) (le_max_right ..)
    (fun d => a (d.lower (le_max_left ..))) c.atFull.ge
  have q : 0 < Order.succ (Z 4) := bot_le.trans_lt (Order.lt_succ _)
  have k := u.trans_le (mul_le_mul_left (Order.lt_succ _).le _)
  obtain ⟨y,r,w⟩ := ((isNormal_mul_right q).lt_iff_exists_lt (R5KNextFixed.limitZ 4)).mp k
  obtain ⟨n,s⟩ := cofinal r
  exact scriptAt (R5KNextFixed.stages f q n) (w.trans ((isNormal_mul_right q).strictMono s)).le o

#print axioms oldPoint
#print axioms endpoint
#print axioms joint
#print axioms compare
#print axioms extend
end R5KFixedTests.Next
