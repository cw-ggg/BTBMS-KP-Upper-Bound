import R5KFixedTestsHost
set_option autoImplicit false
noncomputable section
namespace R5KFixedTests
open Ordinal OmegaY.PTO.Gap R5KVarySeed.Game
open R5KVarySeed hiding cap
open R5KVarySeed.Strip (zeta omegaZeta)
open R5KVarySeed.Fixed (cap)
open R5KLowerGap (J tip rho)
open R5KWorlds (rank)
open R5KFairCompile (OrderD Inc)
open R5KLowerRestart.FairRun (graph order fits)
open R5KIndexedHost (RealSource real)
open R5KFairCheckpoint (target Reached Both sourceAt fromSource bothAbove)
variable {o : OrderD} {P Q : Declared.Order} {i n b : ℕ} {x y : O}

theorem scale (a : Force (J b) x) (p : 0 < x) (n : ℕ) :
    Force (J (b+n)) (x * power n) := by
  induction n with
  | zero => simpa [power] using a
  | succ n ih =>
    rw [power,R5KFairCompile.castNext,opow_succ,← mul_assoc]
    exact Fixed.scale ih (mul_pos p (opow_pos _ (one_pos.trans Fixed.large)))

theorem boost (a : Force (J b) x) (p : 0 < x) (h : y < x * cap) :
    ∃ n, Force (J (b+n)) (x * power n) ∧ y < x * power n := by
  have t := (isNormal_mul_right p).comp (isNormal_opow Fixed.large)
  obtain ⟨z,l,u⟩ := (t.lt_iff_exists_lt isSuccLimit_omega0).mp h
  obtain ⟨n,rfl⟩ := lt_omega0.mp l
  exact ⟨n,scale a p n,u⟩

def OpenAt (o : OrderD) (x : O) := ∃ (Q : Declared.Order) (i n : ℕ),
    RealSource Q ∧ ¬Dynamic o n Q i ∧ x < Order.succ (rank Q i) * cap

theorem OpenAt.bound (a : OpenAt o x) : ∃ b y, Force (J b) y ∧ x < y := by
  obtain ⟨Q,i,n,_,no,h⟩ := a
  have f := forcePoint (n:=max n 14) (le_max_right ..)
    (fun t => no (t.lower (le_max_left ..))) le_rfl
  obtain ⟨m,g,u⟩ := boost f (bot_le.trans_lt (Order.lt_succ _)) h
  exact ⟨_,_,g,u⟩

theorem OpenAt.excludes (a : OpenAt o x) (l : rank Q i ≤ x) : ¬∀ n, Dynamic o n Q i := by
  obtain ⟨b,_,f,h⟩ := a.bound
  exact fun p => h.not_ge ((floor f (p b)).trans l)

theorem ofPoint (p : RealSource Q) (t : ¬Dynamic o n Q i) : OpenAt o (rank Q i) := by
  refine ⟨Q,i,n,p,t,(Order.lt_succ _).trans_le ?_⟩
  have pos : 0 < Order.succ (rank Q i) := bot_le.trans_lt (Order.lt_succ _)
  simpa using (isNormal_mul_right pos).strictMono.monotone (Fixed.large.trans zetaCap).le

theorem available (h : x < cap) : ∀ o, OpenAt o x := by
  obtain ⟨P,p⟩ := host
  obtain ⟨_,Q,c,_,_,test⟩ := endpoint p
  obtain ⟨j,n,e,_,no⟩ := test x h
  exact fun o => e ▸ ofPoint c.source (no o)

def Triple (o : OrderD) (Q : Declared.Order) (i : ℕ) :=
  Both o Q i ∧ ∀ n, Dynamic o n Q i

def Joint (o : OrderD) (x : O) := Reached o x ∨ OpenAt o x

def Cofinal (o : OrderD) := ∀ x < target, Joint o x

theorem Joint.excludes (r : Joint o x) (l : rank Q i ≤ x) : ¬Triple o Q i := by
  rintro ⟨a,b⟩
  exact r.elim (fun h => R5KFairCheckpoint.excludes h l a) (fun h => h.excludes l b)

theorem jointPoint (p : RealSource Q) : Joint o (rank Q i) ↔ ¬Triple o Q i := by
  refine ⟨fun r => r.excludes le_rfl,fun no => ?_⟩
  by_cases a : Both o Q i
  · have b : ¬∀ n, Dynamic o n Q i := fun h => no ⟨a,h⟩
    obtain ⟨n,k⟩ := not_forall.mp b
    exact .inr (ofPoint p k)
  exact .inl (fromSource p.1 a)

theorem cover (h : Cofinal o) : target ≤ Inc o graph.a := by
  by_contra! l
  obtain ⟨Q,i,_,e⟩ := sourceAt l
  exact (h _ l).excludes e.le ⟨bothAbove e.ge,launch e.ge⟩

theorem strict (ac : Acc BTBMS.Std.lt tip) (h : Cofinal (order ac)) : target < rho ac := by
  letI := order ac
  exact (cover h).trans_lt ((typein_lt_type _ graph.a).trans_le (fits ac))

#print axioms strict
#print axioms jointPoint
end R5KFixedTests
