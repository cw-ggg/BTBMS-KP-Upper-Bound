import R5KFullRoute
import R5KDynamicGrid
import R5KCriticalSource

/-! 原图端点和三种原游戏的共同估值。 -/
set_option autoImplicit false
noncomputable section
namespace R5KGraphCeiling
open Ordinal OmegaY.PTO.Gap R5KWorlds R5KLowerGap R5KFairCompile
open R5KLowerRestart.FairRun (graph)
open R5KFairLevels (O)
open R5KFixedTests (Triple Dynamic)
open R5KFairBoundary (PairAt)
variable {o : OrderD} {n k i : ℕ} {Q : Declared.Order} {ρ : Valuation} {β : O}

def End (n : ℕ) (v : D) := ∃ p : D, p < v ∧ Edge n p.val v.val

theorem minimum (o : OrderD) (n : ℕ) : ∃ v, End n v ∧ ∀ u, End n u → ¬u < v := by
  obtain ⟨p,v,l,_,e⟩ := graph.pair n
  exact o.wf.has_min {v | End n v} ⟨v,p,l,e⟩

def floor (o : OrderD) (n : ℕ) := Inc o (minimum o n).choose
def limit (o : OrderD) := ⨆ n, floor o n

theorem floor_le {v : D} (a : End n v) : floor o n ≤ Inc o v := by
  letI := o
  exact (typein_le_typein _).mpr ((minimum o n).choose_spec.2 _ a)

theorem atFloor (o : OrderD) (n : ℕ) : ∃ v, End n v ∧ Inc o v = floor o n :=
  ⟨_,(minimum o n).choose_spec.1,rfl⟩

theorem increasing (o : OrderD) : StrictMono (floor o) := by
  letI := o
  intro n k l
  obtain ⟨v,⟨p,h,e⟩,r⟩ := atFloor o k
  obtain ⟨x,a,u⟩ := graph.reflect n e (between k).1 (prices l)
  have g : End n p := ⟨⟨x,a.trans p.property⟩,a,u⟩
  exact (floor_le g).trans_lt (((typein_lt_typein _).mpr h).trans_eq r)

theorem below (o : OrderD) (n : ℕ) : floor o n < limit o :=
  (increasing o (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup (floor o) _)

theorem upper (o : OrderD) : limit o ≤ Inc o graph.a := by
  letI := o
  apply Ordinal.iSup_le
  intro n
  obtain ⟨p,v,l,m,e⟩ := graph.pair n
  exact (floor_le (v:=v) ⟨p,l,e⟩).trans ((typein_lt_typein _).mpr m).le

theorem script (a : graph.Script o Q) : Q.otp < limit o := by
  letI := o
  obtain ⟨_,_,r,n,_,c,s⟩ := a
  obtain ⟨v,⟨p,l,e⟩,h⟩ := atFloor o n
  have inc : StrictMono (Inc o) := fun _ _ t => (typein_lt_typein _).mpr t
  exact (Arena.read r inc c (s p v l e)).trans_lt
    ((Order.succ_le_iff.mpr (h.trans_lt (increasing o (Nat.lt_succ_self n)))).trans_lt (below o _))

/-- 同一标记，同一估值，三个原世界可以不同。 -/
def Shared (o : OrderD) (ρ : Valuation) (Q : Declared.Order) (i n : ℕ) :=
  (∃ w, Core R5KFairAudit.emptyB o ρ Q i 5 w ∧ Pay w n) ∧
  (∃ w, R5KFairLevels.Core (fun _ _ _ _ => False) o ρ Q i 5 w ∧ R5KFairLevels.Pay w n) ∧
  (∃ w, R5KVarySeed.Game.Core (fun _ _ _ _ => False) o ρ Q i 5 w ∧ R5KVarySeed.Game.Pay w n)

theorem Shared.forget (p : Shared o ρ Q i n) : PairAt o n Q i ∧ Dynamic o n Q i := by
  obtain ⟨⟨_,a,b⟩,⟨_,c,d⟩,_,e,f⟩ := p
  exact ⟨⟨⟨_,ρ,_,c,d⟩,⟨ρ,_,a,b⟩⟩,_,ρ,_,e,f⟩

theorem Shared.lower (p : Shared o ρ Q i n) (l : k ≤ n) : Shared o ρ Q i k := by
  obtain ⟨⟨_,a,b⟩,⟨_,c,d⟩,_,e,f⟩ := p
  exact ⟨⟨_,a,b.lower l⟩,⟨_,c,d.lower l⟩,_,e,f.lower l⟩

theorem Shared.high (p : Shared o ρ Q i n) : floor o n < ρ i := by
  obtain ⟨⟨w,c,x,m,e⟩,_⟩ := p
  have l := w.below x m
  have a : End n w.d := ⟨⟨x,l.trans w.d.property⟩,l,e⟩
  exact (floor_le a).trans_lt (c.lose i (member c.lose c.num))

theorem triple (p : ∀ n, Shared o ρ Q i n) : Triple o Q i :=
  ⟨fun n => (p n).forget.1,fun n => (p n).forget.2⟩

theorem necessary (p : ∀ n, Shared o ρ Q i n) : limit o ≤ ρ i :=
  Ordinal.iSup_le fun n => (p n).high.le

def Covers (o : OrderD) (ρ : Valuation) (Q : Declared.Order) (n : ℕ) :=
  ∀ v, End n v → ∀ j, Inc o v < ρ j → ∃ y, Q.full.lt y j ∧ Inc o v ≤ ρ y

private theorem beginAt {v : D} {W : Type} {A : Arena D W} (r : A.Rules (Inc o))
    (ends : ∀ w, A.pay (k+4) w → End (bank 5 (k+4)) (A.endAt w))
    (start : ∃ w, A.endAt w = v ∧ A.nums w = {i} ∧ A.pay (k+9) w)
    (h : Inc o v < ρ i) (d : Covers o ρ Q (bank 5 (k+4))) :
    ∃ w, A.losing (Inc o) ρ w ∧ A.tag ρ w true (.num i) ∧
      A.tag ρ w true (NumF.noneLeast Q) ∧ A.pay (k+7) w := by
  letI := o
  obtain ⟨w,t,u,b⟩ := start
  have loss : A.losing (Inc o) ρ w := by
    intro j m
    rw [u,Finset.mem_singleton] at m
    rwa [t,m]
  obtain ⟨_,a,z⟩ := r.accept loss b (show i ∈ _ from by simp [u])
  obtain ⟨_,g,neg|pos⟩ := r.decide (a:=NumF.noneLeast Q) a.lose a.paid le_rfl
  · obtain ⟨_,b₁,j,f⟩ := r.splitAll g.lose g.paid neg le_rfl
    obtain ⟨_,b₂,m,s⟩ := r.splitImp b₁.lose b₁.paid f (by decide : 4 ≤ 5)
    obtain ⟨w₃,b₃,a₃,_⟩ := r.splitImp b₂.lose b₂.paid s (by decide : 3 ≤ 5)
    have jm := r.member b₃.lose (b₃.keep m (Nat.zero_le _))
    obtain ⟨y,lt,lo⟩ := d _ (ends w₃ b₃.paid) j (b₃.lose j jm)
    obtain ⟨_,b₄,strict⟩ := r.drop b₃.lose b₃.paid
    obtain ⟨_,q,mem⟩ := r.insert b₄.lose b₄.paid y (((typein_lt_typein _).mpr strict).trans_le lo)
    have kept := q.keep (b₄.keep a₃ (by decide : 2 ≤ 5)) (by decide : 2 ≤ 5)
    obtain ⟨_,b₅,a₅⟩ := r.useAll q.lose q.paid kept y le_rfl (by decide)
    obtain ⟨_,b₆,a₆⟩ := r.accept b₅.lose b₅.paid (b₅.nums mem)
    obtain ⟨_,b₇,a₇⟩ := r.useImp b₆.lose b₆.paid (b₆.keep a₅ (by decide : 1 ≤ 5)) a₆
      (by decide : 1 ≤ 5)
    exact (r.truth b₇.lose a₇ lt).elim
  exact ⟨_,g.lose,g.keep z (Nat.zero_le _),pos,g.paid⟩

theorem launch (h : floor o (bank 5 (k+9)) < ρ i) (d : Covers o ρ Q (bank 5 (k+4))) :
    Shared o ρ Q i (bank 5 (k+7)) := by
  obtain ⟨v,⟨p,l,e⟩,t⟩ := atFloor o (bank 5 (k+9))
  have hi := t.trans_lt h
  refine ⟨?_,?_,?_⟩
  · obtain ⟨_,a,b,c,f⟩ := beginAt (rules R5KFairAudit.emptyB o le_rfl) (by
      rintro w ⟨x,m,y⟩
      have z := w.below x m
      exact ⟨⟨x,z.trans w.d.property⟩,z,y⟩)
      (start _ o 5 (k+9) p v l e i) hi d
    exact ⟨_,⟨a,le_rfl,b,c⟩,f⟩
  · obtain ⟨_,a,b,c,f⟩ := beginAt (R5KFairLevels.rules (fun _ _ _ _ => False) o le_rfl) (by
      rintro w ⟨x,m,y⟩
      have z := w.below x m
      exact ⟨⟨x,z.trans w.d.property⟩,z,y⟩)
      (R5KFairLevels.start _ o 5 (k+9) p v l e i) hi d
    exact ⟨_,⟨a,le_rfl,b,c⟩,f⟩
  obtain ⟨_,a,b,c,f⟩ := beginAt (R5KVarySeed.Game.rules (fun _ _ _ _ => False) o le_rfl) (by
    rintro w ⟨x,m,y⟩
    have z := w.below x m
    exact ⟨⟨x,z.trans w.d.property⟩,z,R5KVarySeed.Game.edge_iff.mp y⟩)
    (R5KVarySeed.Game.start _ o 5 (k+9) p v l e i) hi d
  exact ⟨_,⟨a,le_rfl,b,c⟩,f⟩

theorem shared_iff (d : Covers o ρ Q n) : (∀ k, Shared o ρ Q i k) ↔ limit o ≤ ρ i := by
  refine ⟨necessary,fun h k => ?_⟩
  have g : Covers o ρ Q (bank 5 (n+k+4)) := by
    rintro v ⟨p,l,e⟩
    exact d v ⟨p,l,lower e (by unfold bank; omega)⟩
  exact (launch ((below o _).trans_le h) g).lower (by unfold bank; omega)

def shifted (Q : Declared.Order) (β : O) : Valuation := fun j => β + rank Q j

theorem shiftCovers (h : β ≤ floor o n) : Covers o (shifted Q β) Q n := by
  intro v e j t
  have l := h.trans (floor_le e)
  have a : Inc o v - β < rank Q j := by
    apply (isNormal_add_right β).strictMono.lt_iff_lt.mp
    rwa [Ordinal.add_sub_cancel_of_le l]
  obtain ⟨y,u,r⟩ := predecessor Q a
  exact ⟨y,u,by rw [shifted,r,Ordinal.add_sub_cancel_of_le l]⟩

theorem canonical : (∀ k, Shared o (rank Q) Q i k) ↔ limit o ≤ rank Q i := by
  have e : shifted Q 0 = rank Q := by funext j; simp [shifted]
  simpa only [e] using shared_iff (i:=i) (shiftCovers (Q:=Q) (show 0 ≤ floor o 0 from bot_le))

#print axioms canonical
end R5KGraphCeiling
