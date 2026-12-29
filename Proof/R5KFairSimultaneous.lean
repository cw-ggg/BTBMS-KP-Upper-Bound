import R5KFairSimultaneousSupport
import R5KFairSimultaneousMiss

/-! Exact alignment with the cofinal and started alternatives. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairSimultaneous
open R5KFairAudit R5KFairAxioms R5KFairCompile R5KLogic R5KLowerGap R5KWorlds Ordinal
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic
open OmegaY.PTO.Gap.Thin GapStudy.Separation
open R5KLowerRestart.FairRun (graph order)
open scoped Classical
variable {F : Set Formula} {B : Body} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {w u : World} {i L m : ℕ} {d : Tree F false true [goal Q]} {s : Site}

def Joint (o : OrderD) (ρ : Valuation) (Q : Declared.Order)
    (d : Tree F false true [goal Q]) (i L m : ℕ) (w : World) :=
  (∀ B, Challenge B o ρ Q d i L m w) ∧
  ∀ {β : Type} [DecidableEq β] (label : Site → β), ∃ S, Barrier label o ρ Q d i L m w S

theorem joint (all : ∀ B, Challenge B o ρ Q d i L m w) : Joint o ρ Q d i L m w :=
  ⟨all,fun label => barrier label all⟩

theorem alignment (d : Tree F false true [goal Q]) (ht : d.height+1 < m) (cuts : d.cuts < m)
    (C : Body) : (∀ L ≥ width Q m, Atomic C o Q F L) ↔
      ∀ L ≥ width Q m, ∃ ρ i w, Pay w (bank L (fuel L m)) ∧
        (∀ B, Core B o ρ Q i L w) ∧ Joint o ρ Q d i L m w := by
  rw [← fixedBody d ht cuts C,cofinal d ht cuts]
  constructor
  · intro h L l
    obtain ⟨ρ,i,w,p,t⟩ := h L l
    exact ⟨ρ,i,w,p,fun B => (t B).1,joint (fun B => (t B).2)⟩
  intro h L l
  obtain ⟨ρ,i,w,p,k,t⟩ := h L l
  exact ⟨ρ,i,w,p,fun B => ⟨k B,t.1 B⟩⟩

theorem reenter (h : Remainder o Q F L) : Atomic body o Q F L := by
  obtain ⟨ρ,i,w,p,τ,c,k,j,b,_,_,a,_,t⟩ := h
  exact ⟨ρ,i,w,_,c,k,.source p j b τ a,t⟩

theorem analyse (o : OrderD) (d : Tree F false true [goal Q]) (fin : F.Finite)
    (ht : d.height+1 < m) (cuts : d.cuts < m) :
    graph.Script o Q ∨ ∀ L ≥ width Q m, ∃ ρ i w, Pay w (bank L (fuel L m)) ∧
      (∀ B, Core B o ρ Q i L w) ∧ Joint o ρ Q d i L m w := by
  rcases R5KFairAxioms.analyse o d fin ht cuts with h|⟨n,_,r⟩
  · exact .inl h
  right
  apply (alignment d ht cuts body).mp
  apply (fixedBody d ht cuts body).mp
  exact fun M => ⟨max M n,le_max_left ..,body,reenter (r _ (le_max_right ..))⟩

theorem started_joint (d : Tree F false true [goal Q]) (ht : d.height+1 < m)
    (cuts : d.cuts < m) (budget : width Q m ≤ L) (h : Started o Q i L (fuel L m) u w) :
    Joint o (rank Q) Q d i L m w := by
  have p := paid h
  obtain ⟨_,_,_,_,_,_,_,z⟩ := h
  exact joint fun B => rooted d ht cuts budget (z B).2 p

def Runs (o : OrderD) (Q : Declared.Order) (i : ℕ) :=
  ∀ {F : Set Formula} (d : Tree F false true [goal Q]) {m L : ℕ}, d.height+1 < m →
    d.cuts < m → width Q m ≤ L → ∀ (p v : D) (l : p < v), v < graph.a →
    Edge (bank L (fuel L m + 9)) p.val v.val →
    ∃ w, Started o Q i L (fuel L m) (R5KFairAudit.single i p v l) w ∧ Joint o (rank Q) Q d i L m w

theorem spectrum (ac : Acc BTBMS.Std.lt tip) : Bare.pto Schema.KNamed < rho ac ∨
    ∃ (Q : Declared.Order) (i : ℕ), Bare.proves Schema.KNamed Q ∧
      Inc (order ac) graph.a < Q.otp ∧ Inc (order ac) graph.a = rank Q i ∧
      ¬graph.Script (order ac) Q ∧ (∃ F, Essential Q F) ∧ Runs (order ac) Q i := by
  rcases strengthened ac with h|⟨Q,i,pr,hi,eq,no,_,⟨F,fin,sub,r⟩,t⟩
  · exact .inl h
  obtain ⟨G,_,j⟩ := minimize_source fin sub r
  refine .inr ⟨Q,i,pr,hi,eq,no,⟨G,j⟩,?_⟩
  intro E d m L ht cuts cap p v l b e
  obtain ⟨w,k,a⟩ := t d ht cuts cap p v l b e
  exact ⟨w,k,joint a⟩

theorem frequent {β : Type} (T : Finset β) (P : ℕ → β → Prop) (n : ℕ)
    (h : ∀ L ≥ n, ∃ x ∈ T, P L x) : ∃ x ∈ T, ∀ M, ∃ L ≥ M, P L x := by
  by_contra! fail
  choose! f bound using fail
  obtain ⟨x,j,t⟩ := h (max n (T.sup f)) (le_max_left ..)
  exact bound x j _ ((Finset.le_sup (f := f) j).trans (le_max_right ..)) t

def Return (o : OrderD) (Q : Declared.Order) (d : Tree F false true [goal Q]) (i m L : ℕ)
    (T : Finset Formula) (s : Site) :=
  width Q m ≤ L ∧ ∃ (p v : D) (l : p < v), v < graph.a ∧ Edge (bank L (fuel L m + 9)) p.val v.val ∧
    ∃ w, Started o Q i L (fuel L m) (R5KFairAudit.single i p v l) w ∧
      Barrier Prod.snd o (rank Q) Q d i L m w T ∧ s.2 ∈ T ∧ Hit body o (rank Q) Q d i L m w s

/-- One fixed source occurrence under the standard body and one fixed
minimal set of formula labels. All isolation witnesses use the same start. -/
theorem recurrent (runs : Runs o Q i) (d : Tree F false true [goal Q])
    (ht : d.height+1 < m) (cuts : d.cuts < m) :
    ∃ (T : Finset Formula) (s : Site), s ∈ sites d [] ∧ s.2 ∈ T ∧
      (∀ q ∈ T, q ∈ F ∧ Source.Base q ∧ Residual q) ∧
      ∀ M, ∃ L ≥ M, Return o Q d i m L T s := by
  let U := ((sites d []).image Prod.snd).powerset ×ˢ sites d []
  let P := fun L (x : Finset Formula × Site) => Return o Q d i m L x.1 x.2
  have k : ∀ L ≥ width Q m, ∃ x ∈ U, P L x := by
    intro L b
    obtain ⟨p,v,l,a,e⟩ := graph.pair (bank L (fuel L m + 9))
    obtain ⟨w,j,t⟩ := runs d ht cuts b p v l a e
    obtain ⟨T,c⟩ := t.2 Prod.snd
    obtain ⟨s,g,z⟩ := c.standard
    exact ⟨(T,s),Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr c.1,z.1⟩,b,p,v,l,a,e,w,j,c,g,z⟩
  obtain ⟨⟨T,s⟩,_,r⟩ := frequent U P _ k
  obtain ⟨_,_,_,_,_,_,_,_,_,_,c,j,z⟩ := r 0
  refine ⟨T,s,z.1,j,fun q l => ?_,r⟩
  obtain ⟨a,b,g,_⟩ := c.formulas q l
  exact ⟨a,b,g⟩

theorem necessary (runs : Runs o Q i) (ess : Essential Q F) (d : Tree F false true [goal Q])
    (ht : d.height+1 < m) (cuts : d.cuts < m) :
    ∃ (T : Finset Formula) (s : Site), s ∈ sites d [] ∧ s.2 ∈ T ∧
      (∀ q ∈ T, q ∈ F ∧ Source.Base q ∧ Residual q ∧ ¬Prov (F \ {q}) false true [goal Q] ∧
        ∀ e : Tree F false true [goal Q], ∃ r, (r,q) ∈ sites e []) ∧
      ∀ M, ∃ L ≥ M, Return o Q d i m L T s := by
  obtain ⟨T,s,l,j,k,r⟩ := recurrent runs d ht cuts
  refine ⟨T,s,l,j,fun q a => ?_,r⟩
  obtain ⟨b,c,g⟩ := k q a
  exact ⟨b,c,g,ess.indispensable b,fun e => ess.occurs e b⟩


/-- For the collection case of `necessary`, choose the number of misses
before the budget. Keep one observed visit and its actual substitution. -/
theorem recurring_collect {T : Finset Formula} {p : Formula}
    (returns : ∀ M, ∃ L ≥ M, Return o Q d i m L T s)
    (e : s.2 = Schema.collect p) (mat : Matrix true p) (fresh : ¬p.free false 3) (N : ℕ) :
    ∃ L ≥ N, ∃ (a v : D) (l : a < v), v < graph.a ∧
      Edge (bank L (fuel L m + 9)) a.val v.val ∧
      ∃ w, Started o Q i L (fuel L m) (R5KFairAudit.single i a v l) w ∧
        Barrier Prod.snd o (rank Q) Q d i L m w T ∧
        ∃ u τ, Observed body o (rank Q) Q F i L u (tr τ true s.2) ∧
          (∀ z, Avail u z → ∀ S : Finset Obj, S.card ≤ N →
            ∃ x, member x (τ 2) ∧ x ∉ S ∧ ∀ y, member y z → ¬Solved τ p x y) ∧
          ∃ b f, Step o (rank Q) w b L (L+1+m) f ∧ Visit body o (rank Q) Q i L d initial b ∧
            History body o (rank Q) Q i L u s τ d [] initial b := by
  obtain ⟨L,large,_,a,v,l,b,k,w,start,t,_,r⟩ := returns (size s.2 + 2*N)
  obtain ⟨u,τ,_,obs,h,path⟩ := r.many e mat fresh
  rw [e] at large
  exact ⟨L,by omega,a,v,l,b,k,w,start,t,u,τ,obs,fun z j S g => h z j S (by omega),path⟩

#print axioms spectrum
#print axioms necessary
#print axioms analyse
#print axioms recurring_collect
end R5KFairSimultaneous
