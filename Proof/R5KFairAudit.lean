import R5KFairAuditGraft
import R5KFairAuditKeep

/-! The numerical prefix can be fixed before choosing the body.
Only the subsequent traversal and the terminal obligation may vary. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairAudit
open R5KLowerGap R5KFairCompile R5KLogic R5KWorlds Ordinal
open R5KLowerRestart.FairRun (X graph order fits)
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic
open OmegaY.PTO.Gap.Thin GapStudy.Separation
variable {o : OrderD} {Q : Declared.Order} {i L k : ℕ} {p v : D}

def single (i : ℕ) (p v : D) (l : p < v) : World :=
  ⟨v,{p.val},by simpa using (show p.val < v.val from l),{i},0⟩

def Started (o : OrderD) (Q : Declared.Order) (i L k : ℕ) (u w : World) :=
  Lose o (rank Q) u ∧ Pay u (bank L (k+9)) ∧
  ∃ t f g, Step o (rank Q) u t L (k+8) f ∧ Step o (rank Q) t w L (k+7) g ∧
    ∀ B : Body, H B o (rank Q) t (.num true (.num i)) ∧ Core B o (rank Q) Q i L w

theorem launch (len : 5 ≤ L) (l : p < v) (e : Edge (bank L (k+9)) p.val v.val)
    (hi : Inc o v < rank Q i) : ∃ w, Started o Q i L k (single i p v l) w := by
  letI := o
  have inc : StrictMono (Inc o) := fun _ _ t => (typein_lt_typein _).mpr t
  have r := rules emptyB o len
  let u := single i p v l
  have lose : Lose o (rank Q) u := by
    intro j m; rw [show u.A = {i} from rfl,Finset.mem_singleton] at m
    subst j; exact hi
  have pay : Pay u (bank L (k+9)) := ⟨_,Finset.mem_singleton_self _,e⟩
  obtain ⟨t,f,a,h⟩ := accept (B := emptyB) lose pay (i := i) (Finset.mem_singleton_self _)
  obtain ⟨w,g,d,neg|pos⟩ := chooseNum (B := emptyB) (a := NumF.noneLeast Q) a.lose a.paid len
  · obtain ⟨_,b₁,j,n⟩ := r.splitAll d.lose d.paid neg le_rfl
    obtain ⟨_,b₂,m,s⟩ := r.splitImp b₁.lose b₁.paid n (by decide : 4 ≤ 5)
    obtain ⟨_,b₃,z,_⟩ := r.splitImp b₂.lose b₂.paid s (by decide : 3 ≤ 5)
    have jm := r.member b₃.lose (b₃.keep m (Nat.zero_le _))
    obtain ⟨y,lt,eq⟩ := predecessor Q (b₃.lose j jm)
    obtain ⟨_,b₄,strict⟩ := r.drop b₃.lose b₃.paid
    obtain ⟨_,q,member⟩ := r.insert b₄.lose b₄.paid y ((inc strict).trans_eq eq.symm)
    have kept := q.keep (b₄.keep z (by decide : 2 ≤ 5)) (by decide : 2 ≤ 5)
    obtain ⟨_,b₅,a₅⟩ := r.useAll q.lose q.paid kept y le_rfl (by decide)
    obtain ⟨_,b₆,a₆⟩ := r.accept b₅.lose b₅.paid (b₅.nums member)
    obtain ⟨_,b₇,a₇⟩ := r.useImp b₆.lose b₆.paid (b₆.keep a₅ (by decide : 1 ≤ 5)) a₆
      (by decide : 1 ≤ 5)
    exact (r.truth b₇.lose a₇ lt).elim
  have z : Core emptyB o (rank Q) Q i L w :=
    ⟨d.lose,len,h.carry d.toKeep (cheap (Nat.zero_le _) _),pos⟩
  exact ⟨w,lose,pay,t,f,g,a,d,fun B => ⟨(independent ..).mp h,switch B z⟩⟩

theorem paid {w u : World} (s : Started o Q i L k u w) : Pay w (bank L k) := by
  obtain ⟨_,_,_,_,_,_,d,_⟩ := s
  exact d.paid.lower (by unfold bank; omega)

variable {F : Set Formula} {m : ℕ}

def fuel (L m : ℕ) := L+1+m+1

theorem exactRank (d : Tree F false true [goal Q]) (ht : d.height+1 < m)
    (cuts : d.cuts < m) (budget : width Q m ≤ L) (l : p < v)
    (e : Edge (bank L (fuel L m + 9)) p.val v.val) :
    Inc o v < rank Q i ↔ ∃ w, Started o Q i L (fuel L m) (single i p v l) w ∧
      ∀ B : Body, Challenge B o (rank Q) Q d i L m w := by
  constructor
  · intro h
    obtain ⟨w,s⟩ := launch (by unfold width at budget; omega) l e h
    refine ⟨w,s,?_⟩
    have a := paid s
    obtain ⟨_,_,_,_,_,_,_,z⟩ := s
    exact fun B => rooted d ht cuts budget (z B).2 a
  rintro ⟨_,s,_⟩
  exact s.1 i (Finset.mem_singleton_self _)

theorem strengthened (ac : Acc BTBMS.Std.lt tip) : Bare.pto Schema.KNamed < rho ac ∨
    ∃ (Q : Declared.Order) (i : ℕ), Bare.proves Schema.KNamed Q ∧
      Inc (order ac) graph.a < Q.otp ∧ Inc (order ac) graph.a = rank Q i ∧
      ¬graph.Script (order ac) Q ∧ (∀ n, ¬Levels Q n (fun _ => True)) ∧
      (∃ (F : Set Formula), F.Finite ∧ F ⊆ Source.theory ∧ Prov F false true [goal Q]) ∧
      ∀ {F : Set Formula} (d : Tree F false true [goal Q]) {m L : ℕ}, d.height+1 < m →
        d.cuts < m → width Q m ≤ L → ∀ (p v : D) (l : p < v), v < graph.a →
        Edge (bank L (fuel L m + 9)) p.val v.val →
        ∃ w, Started (order ac) Q i L (fuel L m) (single i p v l) w ∧
          ∀ B : Body, Challenge B (order ac) (rank Q) Q d i L m w := by
  letI := order ac
  have inc : StrictMono (Inc (order ac)) := fun _ _ t => (typein_lt_typein _).mpr t
  by_cases h : Bare.pto Schema.KNamed < rho ac
  · exact .inl h
  right
  have high : ∃ Q, Bare.proves Schema.KNamed Q ∧ Inc (order ac) graph.a < Q.otp := by
    by_contra! all
    exact h ((Bare.pto_le all).trans_lt ((typein_lt_type _ graph.a).trans_le (fits ac)))
  obtain ⟨Q,pr,hi⟩ := high
  letI := Q.full.wo
  obtain ⟨i,e⟩ := typein_surj Q.full.lt (hi.trans_le Q.bound)
  have atRank : Inc (order ac) graph.a = rank Q i := e.symm
  have no : ¬graph.Script (order ac) Q := by
    rintro ⟨_,_,r,n,_,c,s⟩
    obtain ⟨p,v,l,m,k⟩ := graph.pair n
    exact hi.not_ge ((Arena.read r inc c (s p v l k)).trans (Order.succ_le_iff.mpr (inc m)))
  refine ⟨Q,i,pr,hi,atRank,no,fun _ u => no (script _ u),root_of_proof Q pr,?_⟩
  intro F d m L ht cuts budget p v l small edge
  exact (exactRank d ht cuts budget l edge).mp ((inc small).trans_eq atRank)

/-- Erasing the terminal label is strictly weaker at one world. Across
unbounded widths, any observed core permits a fresh run for every body. -/
theorem cofinal (d : Tree F false true [goal Q]) (ht : d.height+1 < m) (cuts : d.cuts < m) :
    (∀ M : ℕ, ∃ L ≥ M, ∃ B, Atomic B o Q F L) ↔
    ∀ L ≥ width Q m, ∃ ρ i w, Pay w (bank L (fuel L m)) ∧
      ∀ B, Core B o ρ Q i L w ∧ Challenge B o ρ Q d i L m w := by
  constructor
  · intro h L cap
    obtain ⟨R,l,B,ρ,i,w,_,z,p,_⟩ := h (L+m+1)
    have pay : Pay w (bank L (fuel L m)) := p.lower (by unfold bank fuel; omega)
    refine ⟨ρ,i,w,pay,?_⟩
    intro C
    have r := switch C z
    have c : Core C o ρ Q i L w := ⟨r.lose,by unfold width at cap; omega,r.num,r.bad⟩
    exact ⟨c,rooted d ht cuts cap c pay⟩
  intro h M
  obtain ⟨_,_,_,_,z⟩ := h (max M (width Q m)) (le_max_right ..)
  exact ⟨_,le_max_left ..,emptyB,forget (z emptyB).2⟩

theorem fixedBody (d : Tree F false true [goal Q]) (ht : d.height+1 < m) (cuts : d.cuts < m)
    (C : Body) : (∀ M : ℕ, ∃ L ≥ M, ∃ B, Atomic B o Q F L) ↔
    ∀ L ≥ width Q m, Atomic C o Q F L := by
  constructor
  · intro h L cap
    obtain ⟨_,_,_,_,z⟩ := (cofinal d ht cuts).mp h L cap
    exact forget (z C).2
  intro h M
  exact ⟨max M (width Q m),le_max_left ..,C,h _ (le_max_right ..)⟩
end R5KFairAudit
