import R5TRAlignment

/-! Unrestricted requests, a single late occurrence, and the one-empty-key parent. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TRTerminal
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment
open R5WCode Encodable Denumerable
open TBMS.Native (Entry Column)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section

open R5TRAlignment.Frame
variable {M : Model} {G : Ground M} {S : Axis M}

/-- `bound x` bounds the frozen history of x, padded by the initial sign on
non-records. The two clock properties are independent of all the forests. -/
structure Fair (G : Ground M) (S : Axis M) where
  copies : M.F
  bound : M.R → M.R
  low : ∀ {X : Type} {Γ : Ctx M X} {x}, Real Γ x → Real Γ (fun z => bound (x z))
  domain : ∀ x, S.has (bound x)
  bounded : ∀ u, (∀ i, S.has (G.col u i)) → ∃ b, S.has b ∧ ∀ i, S.lt (G.col u i) b
  cofinal : ∀ q b, S.has b → ∃ α, S.has α ∧ S.lt b α ∧ G.edge copies q α

namespace Fair
variable (T : Fair G S)

def eligible (q α : M.R) := S.has α ∧ G.edge T.copies q α ∧
  ∀ i, S.lt (T.bound (G.col q i)) α

def late (q α : M.R) := T.eligible q α ∧ ∀ b, T.eligible q b → ¬ S.lt b α

theorem eligibleLow (p : Paid S) : Binary (M:=M) T.eligible := by
  intro _ _ _ _ a b
  refine (p.low.has b).and ((G.edge_def (Term.const _) a b).and (allN ?_))
  intro _ _ _ r _ h
  exact (T.low (G.col_def (real (r.real a)) (num h))).binary (real (r.real b)) p.low.lt

theorem lateLow (p : Paid S) : Binary (M:=M) T.late := by
  intro _ _ _ _ a b
  exact (T.eligibleLow p a b).and (allR fun _ r _ h =>
    (T.eligibleLow p (r.real a) h).imp (p.low.lt h (r.real b)).neg)

def retained (p : Paid S) := (binary_family G (T.lateLow p)).choose

theorem issued (p : Paid S) (q α : M.R) : G.edge (T.retained p) q α ↔ T.late q α :=
  (binary_family G (T.lateLow p)).choose_spec _ _

theorem issue (p : Paid S) (q : M.R) : ∃! α, G.edge (T.retained p) q α := by
  obtain ⟨u,h⟩ := G.of_bits (P:=fun i j => M.lower j (T.bound (G.col q i)))
    (fun i j => (num j).mem (T.low (G.col_def (Real.const _) (num i))))
  have eq (i) : G.col u i = T.bound (G.col q i) := M.real_ext (h i)
  obtain ⟨b,t,l⟩ := T.bounded u (fun i => by rw [eq]; exact T.domain _)
  obtain ⟨a,c,r,v⟩ := T.cofinal q b t
  have e : T.eligible q a := ⟨c,v,fun i => p.order.trans _ _ _ (T.domain _) t c
    (by rw [←eq]; exact l i) r⟩
  obtain ⟨F,m⟩ := unary_family G.low (P:=T.eligible q) (fun z => T.eligibleLow p (Term.const _) z)
  obtain ⟨α,d,g,j⟩ := p.wf F ⟨_,c,(m _).mpr e⟩
  have first : T.late q α := ⟨(m _).mp g,fun z k u => j z k.1 u ((m _).mpr k)⟩
  refine ⟨α,(T.issued p _ _).mpr first,fun β y => ?_⟩
  have last := (T.issued p _ _).mp y
  rcases p.order.tri _ _ last.1.1 d with lt|eq'|lt
  · exact (first.2 _ last.1 lt).elim
  · exact eq'
  exact (last.2 _ first.1 lt).elim
end Fair

variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} (f : Frame path R)

def closed (rel : M.F) : Axis M where
  has x := ∃ i a c, x = mother G i a (G.numeral G.zero) ∧
    program pr_column R (R.pair (f.p.stateAt i) a) = R.S c ∧ program pr_cut R c = R.zero
  lt := G.edge rel

theorem closedLow (rel : M.F) : (closed f rel).Defined := by
  refine ⟨?_,fun a b => G.edge_def (Term.const _) a b⟩
  intro _ _ _ t
  refine exN ?_
  intro _ _ _ r _ u
  refine exN ?_
  intro _ _ _ p _ v
  refine exN ?_
  intro _ _ _ k _ h
  have I := num ((p.trans k).num u)
  have A := num (k.num v)
  refine ((real ((r.trans (p.trans k)).real t)).eq
    (((I.pair G A).numeral G).pair G (Real.const _))).and ?_
  rw [←f.p.pack,←f.p.succ]
  exact ((appLow (R:=R) (program_pr pr_column) ((f.stateLow I).pair G A)).eq
    ((num h).next G)).and ((appLow (R:=R) (program_pr pr_cut) (num h)).eq (Local.Num.const _))

theorem linkLow {X : Type} {Γ : Ctx M X} {i a b : X → M.N}
    (u : Local.Num Γ i) (v : Local.Num Γ a) (w : Local.Num Γ b) :
    Simple Γ (fun z => Link R (f.p.stateAt (i z)) (a z) (b z)) := by
  unfold Link
  rw [←f.p.pack,←f.p.succ]
  refine exN ?_
  intro _ _ _ r _ c
  refine exN ?_
  intro _ _ _ s _ k
  refine exN ?_
  intro _ _ _ t _ h
  refine exN ?_
  intro _ _ _ d _ q
  have z := s.trans (t.trans d)
  have l := r.trans z
  have C := num (z.num c)
  have K := num ((t.trans d).num k)
  have A := v.comp l
  exact ((appLow (R:=R) (program_pr pr_column) ((f.stateLow (u.comp l)).pair G A)).eq
    (C.next G)).and (((appLow (R:=R) (program_pr pr_first)
      (appLow (R:=R) (program_pr pr_cut) C)).eq ((K.pair G (num (d.num h))).next G)).and
      ((K.eq ((num q).next G)).and ((appLow (R:=R) (program_pr pr_resolve)
        (A.pair G (num q))).eq ((w.comp l).next G))))

/-- `blocks` reads membership in S_b at the source time. The request lists
mothers only. There is no range index, no height restriction and no grade test. -/
def Child (blocks signs : M.F) (q t : M.R) := ∃ j i b a d α,
  G.col q j = mother G i b d ∧ G.edge signs q α ∧
  t = mother G i a (G.pair α (G.col q j)) ∧
  G.edge blocks (G.numeral (G.pack i b)) (G.numeral a) ∧ Link R (f.p.stateAt i) a b

theorem childLow (blocks signs : M.F) : Binary (M:=M) (Child f blocks signs) := by
  intro _ _ _ _ q t
  refine exN ?_
  intro _ _ _ p _ j
  refine exN ?_
  intro _ _ _ r _ i
  refine exN ?_
  intro _ _ _ s _ b
  refine exN ?_
  intro _ _ _ u _ a
  refine exR ?_
  intro _ _ _ v _ d
  refine exR ?_
  intro _ _ _ w _ α
  have k := v.trans w
  have y := u.trans k
  have z := s.trans y
  have l := r.trans z
  have m' := p.trans l
  have I := num (z.num i)
  have B := num (y.num b)
  have A := num (k.num a)
  have Q := real (m'.real q)
  have N := G.col_def Q (num (l.num j))
  exact (N.eq (((I.pair G B).numeral G).pair G (real (w.real d)))).and
    ((Q.edge G (real α) (Term.const _)).and (((real (m'.real t)).eq
      (((I.pair G A).numeral G).pair G ((real α).pair G N))).and
      ((((I.pair G B).numeral G).edge G (A.numeral G) (Term.const _)).and (linkLow f I A B))))

def pool (blocks signs rel : M.F) : Pools G :=
  ⟨(binary_family G (childLow f blocks signs)).choose,rel⟩

theorem child_iff (blocks signs rel : M.F) (q t : M.R) :
    ((pool f blocks signs rel).row q).has t ↔ Child f blocks signs q t :=
  (binary_family G (childLow f blocks signs)).choose_spec _ _

theorem parentOfChild (facts : Facts M) {blocks signs rel : M.F} {q t : M.R}
    (h : ((pool f blocks signs rel).row q).has t) :
    ∃ j i b a d α c, G.col q j = mother G i b d ∧ G.edge signs q α ∧
      t = mother G i a (G.pair α (G.col q j)) ∧
      program pr_column R (R.pair (f.p.stateAt i) a) = R.S c ∧
      f.Points i a (program pr_skip R c) b ∧ program pr_number R b < program pr_number R a := by
  obtain ⟨j,i,b,a,d,α,e,v,r,_,c,k,H,y,hc,first,kp,res⟩ := (child_iff f _ _ _ _ _).mp h
  have atj := slot_of_column R facts hc (program pr_skip R c)
  rw [←(firstLaw R facts c).2.2.2,first,kp] at atj
  exact ⟨_,_,_,_,_,_,_,e,v,r,hc,⟨_,_,atj,res⟩,(preserve R facts R.zero b a y res).2.1⟩

def fixedSign (G : Ground M) (z : M.R) :=
  (binary_family G (E:=fun _ b => b = z) (fun _ t => Simple.eqR t (Term.const _))).choose

omit [LinearOrder M.N] [Zero M.N] in
theorem fixedSign_iff (G : Ground M) (z q b : M.R) : G.edge (fixedSign G z) q b ↔ b=z :=
  (binary_family G (E:=fun _ b => b = z) (fun _ t => Simple.eqR t (Term.const _))).choose_spec q b

end
end R5TRTerminal
