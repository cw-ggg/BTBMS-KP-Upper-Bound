import R5TRTrackRange
set_option autoImplicit false
namespace R5TRTrack
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
noncomputable section

variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}
  {m : ℕ} {G : Local.Ground M} (P : Path R m G)

/-- Physical projection of a first-table record. The source time is fixed for the
whole log. The last column is at index `last`, so even a singleton has a root. -/
structure Record where
  time : M.N
  log : M.N
  last : M.N
  root : ∃ c, program pr_column R (R.pair (P.stateAt time) (R.M.atIndex log 0)) = R.S c
  chain : ∀ j, j < last → Link R (P.stateAt time) (R.M.atIndex log (R.M.S j)) (R.M.atIndex log j)

namespace Record
variable {P}

abbrev addr (T : Record P) (j : M.N) := R.M.atIndex T.log j
abbrev tip (T : Record P) := T.addr T.last
abbrev source (T : Record P) := P.stateAt T.time

/-- Occurrence keys keep the time even if two source trees or columns have the same code. -/
def key (T : Record P) (j : M.N) := R.pair T.time (T.addr j)

theorem key_eq (T U : Record P) (j k : M.N) :
    T.key j = U.key k ↔ T.time = U.time ∧ T.addr j = U.addr k := by
  constructor
  · intro h
    have e := congrArg R.left h
    have f := congrArg R.right h
    simp only [key,R.left_pair,R.right_pair] at e f
    exact ⟨e,f⟩
  · rintro ⟨a,b⟩; rw [key,key,a,b]

theorem single (i a c : M.N) (e : program pr_column R (R.pair (P.stateAt i) a) = R.S c) :
    ∃ T : Record P, T.time = i ∧ T.last = 0 ∧ T.tip = a := by
  obtain ⟨d,h,_⟩ := R.M.append 0 0 a
  exact ⟨⟨i,d,0,⟨c,h.symm ▸ e⟩,fun j hj => (not_lt.mpr (R.M.zero j) hj).elim⟩,rfl,rfl,h⟩

theorem append (T : Record P) (b : M.N) (e : Link R T.source b T.tip) :
    ∃ U : Record P, U.time = T.time ∧ U.last = R.M.S T.last ∧ U.tip = b ∧
      ∀ j, j ≤ T.last → U.key j = T.key j := by
  obtain ⟨d,h,pre⟩ := R.M.append T.log (R.M.S T.last) b
  have same (j) (hj : j ≤ T.last) := pre j (R.M.lt_next_iff.mpr hj)
  refine ⟨⟨T.time,d,R.M.S T.last,?_,?_⟩,rfl,rfl,h,fun j hj => congrArg (R.pair T.time) (same j hj)⟩
  · rw [same _ (R.M.zero _)]
    exact T.root
  · intro j hj
    rw [pre j hj]
    rcases R.M.cleave hj with l|rfl
    · rw [same _ ((R.M.next _ _).mpr l)]
      exact T.chain j l
    rw [h]; exact e

theorem range (facts : Facts M) (T : Record P) {s i : M.N}
    (lo : i ≤ T.last) (e : InHeight R s (T.addr i)) : InHeight R s T.tip := by
  let p (j : M.N) := i ≤ j → j ≤ T.last → InHeight R s (T.addr j)
  have ad : Geo.Ad R.M p := by
    have f := (internal R (program_pr pr_slice)).comp
      ((R.M.K s).pair ((R.M.K T.log).idx R.M.idFn))
    apply ((R.M.K i).le R.M.idFn).imp
    apply (R.M.idFn.le (R.M.K T.last)).imp
    apply ((R.M.K (program pr_heightPath R s)).eq f).of_eq
    intro j
    rw [←R.p]; rfl
  refine R.M.ind ad ?_ ?_ T.last lo le_rfl
  · intro a _
    rwa [le_antisymm (R.M.zero _) a]
  intro j ih h₁ h₂
  rcases h₁.eq_or_lt with h|h
  · rw [←h]; exact e
  have l := (R.M.next _ _).mp h₂
  obtain ⟨_,_,_,q,_,_,_,w⟩ := T.chain j l
  exact (preserve R facts s _ _ q w).2.2 (ih (R.M.lt_next_iff.mp h) l.le)

/-- A later cut may change the slot. A return to a frozen number in the original
height resolves to the very same address, with the original time still attached. -/
theorem locate (facts : Facts M) (T : Record P) {i j k h : M.N}
    (hi : i < T.last)
    (inside : InHeight R (R.pair (T.addr i) j) (T.addr (R.M.S i)))
    (residual : program pr_slot R (R.pair T.source (R.pair T.tip k)) =
      R.S (R.pair (R.S (program pr_number R (T.addr i))) h)) :
    InHeight R (R.pair (T.addr i) j) T.tip ∧
    program pr_resolve R (R.pair T.tip (program pr_number R (T.addr i))) = R.S (T.addr i) ∧
    ∃ c, program pr_column R (R.pair T.source (T.addr i)) = R.S c ∧
      program pr_number R (T.addr i) < program pr_number R T.tip := by
  have u := T.range facts ((R.M.next _ _).mpr hi) inside
  have r := host R facts _ _ _ u
  obtain ⟨q,b,c,eq,w,_,l,a⟩ := parent R facts (P.valid T.time) residual
  have inj : Function.Injective R.S := by
    intro x y h
    rw [R.s] at h
    exact le_antisymm (R.M.lt_next_iff.mp (h ▸ R.M.lt_next x))
      (R.M.lt_next_iff.mp (h.symm ▸ R.M.lt_next y))
  have ha := inj eq
  rw [←ha,r] at w
  rw [←inj w] at a l
  exact ⟨u,r,c,a,l⟩
end Record

end
end R5TRTrack
