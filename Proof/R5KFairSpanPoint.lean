import R5KFairSpanMap
import R5KFairSpanInterval

/-! For each fixed price the existence of a common core depends on just one
ordinal, the rank of the marked point. The target proof can be changed. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairSpan
open R5KLowerGap R5KFairCompile R5KFairAudit R5KWorlds R5KLogic
open R5KLowerRestart.FairRun (graph)
open R5KFairLevels (O)
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic Ordinal
variable {Q P : Declared.Order} {i j n L m : ℕ} {o : OrderD} {F : Set Formula}

theorem point (h : rank Q i ≤ rank P j) : ∃ s : Segment Q P, s.Closed ∧ s.dom i ∧ s.map i = j := by
  classical
  letI := Q.full.wo
  letI := P.full.wo
  let D := fun k => rank Q k ≤ rank Q i
  have pick (k : ℕ) : ∃ y, (k = i → y = j) ∧ (rank Q k < rank Q i → rank P y = rank Q k) := by
    by_cases l : rank Q k < rank Q i
    · obtain ⟨y,_,r⟩ := predecessor P (l.trans_le h)
      exact ⟨y,fun e => (l.ne (congrArg (rank Q) e)).elim,fun _ => r⟩
    exact ⟨j,fun _ => rfl,fun e => (l e).elim⟩
  choose f g using pick
  have same : f i = j := (g i).1 rfl
  have le {k : ℕ} (l : D k) : rank Q k ≤ rank P (f k) := by
    rcases l.lt_or_eq with lt|eq
    · exact ((g k).2 lt).ge
    have r : k = i := (typein_inj Q.full.lt).mp eq
    rwa [r,same]
  have inc {k l : ℕ} (d : D l) (e : rank Q k < rank Q l) : rank P (f k) < rank P (f l) :=
    ((g k).2 (e.trans_le d)).trans_lt (e.trans_le (le d))
  refine ⟨⟨D,f,?_,
    fun _ d l => (typein_lt_typein _).mp (inc d ((typein_lt_typein _).mpr l))⟩,fun d l => ((typein_lt_typein _).mpr l).le.trans d,le_rfl,same⟩
  intro k a l b e
  rcases lt_trichotomy (rank Q k) (rank Q l) with c|c|c
  · exact ((inc b c).ne (congrArg (rank P) e)).elim
  · exact (typein_inj Q.full.lt).mp c
  exact ((inc a c).ne (congrArg (rank P) e.symm)).elim

def Charged (o : OrderD) (n : ℕ) (Q : Declared.Order) (i : ℕ) :=
  ∃ ρ w, Core emptyB o ρ Q i 5 w ∧ Pay w n

theorem Charged.above (a : Charged o n Q i) (l : rank Q i ≤ rank P j) : Charged o n P j := by
  obtain ⟨s,cl,h,rfl⟩ := point l
  obtain ⟨ρ,w,c,p⟩ := a
  exact ⟨_,_,s.core cl emptyB h c p⟩

theorem Charged.lower (a : Charged o n Q i) (l : m ≤ n) : Charged o m Q i := by
  obtain ⟨ρ,w,c,p⟩ := a
  exact ⟨ρ,w,c,p.lower l⟩

def Tested (o : OrderD) (n : ℕ) (Q : Declared.Order) (i : ℕ)
    (d : Tree F false true [goal Q]) (L m : ℕ) :=
  ∃ ρ w, Pay w n ∧ ∀ B : Body, Core B o ρ Q i L w ∧ Challenge B o ρ Q d i L m w

theorem tested (d : Tree F false true [goal Q]) (ht : d.height+1 < m)
    (cut : d.cuts < m) (len : width Q m ≤ L) (pay : bank L (fuel L m) ≤ n) :
    Tested o n Q i d L m ↔ Charged o n Q i := by
  constructor
  · rintro ⟨ρ,w,p,g⟩
    have c := (g emptyB).1
    exact ⟨ρ,w,⟨c.lose,le_rfl,c.num,c.bad⟩,p⟩
  rintro ⟨ρ,w,c,p⟩
  refine ⟨ρ,w,p,fun B => ?_⟩
  have t := switch B c
  have k : Core B o ρ Q i L w := ⟨t.lose,by unfold width at len; omega,t.num,t.bad⟩
  exact ⟨k,rooted d ht cut len k (p.lower pay)⟩

theorem close (h : ∀ i, ¬Charged o n Q i) : graph.Script o Q := by
  refine ⟨World,game emptyB o 5,rules emptyB o le_rfl,_,n,?_,start emptyB o 5 _⟩
  intro ρ i w l p k b
  have pay : Pay w (bank 5 n) := p
  exact h i ⟨ρ,w,⟨l,le_rfl,k,b⟩,pay.lower (by unfold bank; omega)⟩

theorem charged (h : ¬graph.Script o Q) (n : ℕ) : ∃ i, Charged o n Q i := by
  by_contra! a
  exact h (close a)

/-- A test may use another program and another actual tree for each marked
point. Only the cost cap must be shared by the points of one input. -/
def CheckPoint (o : OrderD) (n : ℕ) (r : O) :=
  ∃ (P : Declared.Order) (j : ℕ) (F : Set Formula) (d : Tree F false true [goal P]) (L m : ℕ),
    F.Finite ∧ F ⊆ Source.theory ∧ d.height+1 < m ∧ d.cuts < m ∧ width P m ≤ L ∧
    bank L (fuel L m) ≤ n ∧ r ≤ rank P j ∧ ¬Tested o n P j d L m

theorem singlePoint (h : ∀ i, CheckPoint o n (rank Q i)) : graph.Script o Q := by
  apply close (n:=n)
  intro i a
  obtain ⟨_,_,_,d,_,_,_,_,ht,cut,len,pay,l,no⟩ := h i
  exact no ((tested d ht cut len pay).mpr (a.above l))

theorem entire (d : Tree F false true [goal Q]) (ht : d.height+1 < m)
    (cut : d.cuts < m) (len : width Q m ≤ L) (pay : bank L (fuel L m) ≤ n)
    (neg : ¬Tested o n Q i d L m) (h : P.full.otp ≤ Order.succ (rank Q i)) : graph.Script o P := by
  letI := P.full.wo
  refine close (n:=n) (fun j a => neg ((tested d ht cut len pay).mpr (a.above ?_)))
  exact Order.lt_succ_iff.mp ((typein_lt_type P.full.lt j).trans_le h)

#print axioms entire
end R5KFairSpan
