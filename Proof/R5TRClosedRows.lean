import R5TRClosedAlphabet
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosed
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRAlignment.Frame R5TRRegistration R5TRClock
open R5TRSplit (startAt total part)
open R5TRLastWord (trunk)
open R5UpperKernel (weakIndex weak_test)
open R4Validity (enc)
open TBMS.Native (Expr ExprLt)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {X : Type} {Γ : Ctx M X}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {m : ℕ} {path : R5TRClock.Path m G}
  (f : Frame path R)
open R5TRTerminal (forests closed Body Children)
open R5TRReadback (Letters)

def field (s i : M.N) := if i < totalAt R (f.p.stateAt s) then embed G (G.numeral (digit R (f.p.stateAt s) i)) else stop G

def Row (s : M.N) (v : M.R) := ∀ i, G.col v i = field f s i

include f in
theorem locLow {x i : X → M.N} (a : Local.Num Γ x) (b : Local.Num Γ i) :
    Local.Num Γ (fun j => atRank R (x j) (i j)) := by
  unfold atRank startAt
  rw [←f.p.pack]
  exact appLow (R:=R) (program_pr R5TRSplit.pr_place) (((Local.Num.const _).pair G a).pair G b)

theorem fieldLow {s i : X → M.N} (a : Local.Num Γ s) (b : Local.Num Γ i) :
    Real Γ (fun j => field f (s j) (i j)) := by
  have z := f.stateLow a
  have h : Local.Num Γ (fun j => totalAt R (f.p.stateAt (s j))) := by
    unfold totalAt total
    rw [←f.p.pack]; exact appLow (R:=R) (program_pr R5TRSplit.pr_total) ((Local.Num.const _).pair G z)
  have d : Local.Num Γ (fun j => addr R (f.p.stateAt (s j)) (i j)) := by
    unfold addr; rw [←f.p.pack]; exact (Local.Num.const _).pair G (locLow f z b)
  have v := b.lt h
  simp only [R.less] at v
  exact R5TRReadback.branch v ((Real.const _).pair G ((keyLow f a d).numeral G)) (Real.const _)

def Encodes (x v : M.R) := ∃ s, x = G.numeral s ∧ Row f s v

theorem encodesLow : Binary (M:=M) (Encodes f) := by
  intro _ _ _ _ x v
  refine exN ?_
  intro _ _ _ r _ s
  refine ((real (r.real x)).eq ((num s).numeral G)).and (allN ?_)
  intro _ _ _ t _ i
  exact (G.col_def (real ((r.trans t).real v)) (num i)).eq (fieldLow f (num (t.num s)) (num i))

def rows := (binary_family G (encodesLow f)).choose

theorem rowAt (s : M.N) (v : M.R) : G.edge (rows f) (G.numeral s) v ↔ Row f s v := by
  refine ((binary_family G (encodesLow f)).choose_spec _ _).trans ⟨?_,fun t => ⟨_,rfl,t⟩⟩
  rintro ⟨_,e,r⟩
  rwa [G.numeral_inj e]

theorem rowExists (s : M.N) : ∃ v, Row f s v := by
  obtain ⟨v,e⟩ := G.of_bits (P:=fun i j => M.lower j (field f s i))
    (fun i j => (num j).mem (fieldLow f (Local.Num.const _) (num i)))
  exact ⟨v,fun i => M.real_ext (e i)⟩

local notation "A" => sum G (point G) (alphabet f)
variable {s t i : M.N} {u v : M.R}

theorem used (facts : Facts M) (h : i < totalAt R (f.p.stateAt s)) :
    (alphabet f).has (G.numeral (digit R (f.p.stateAt s) i)) := by
  have z := (validRow facts (f.p.valid s) i).2.2.1 h
  exact ⟨_,(graphAt f _ _).mpr ⟨s,_,⟨R.zero,z⟩,rfl,rfl⟩⟩

theorem padded (facts : Facts M) (h : Row f s v) : (words G (alphabet f)).has v := by
  have mem (j) : (A).has (G.col v j) := by
    rw [h,field]
    split
    · rename_i l; exact .inr ⟨_,used f facts l,rfl⟩
    exact .inl ⟨_,rfl,rfl⟩
  let L := letters f facts
  refine ⟨mem,R5TRSplit.weak (R5TRSplit.paddedDef L) (R5TRSplit.paddedLinear L) mem ?_,
    totalAt R (f.p.stateAt s),by rw [h,field,if_neg (lt_irrefl _)]⟩
  intro j lt
  rw [h,h,field,field,Ground.succ,f.p.succ] at lt
  have last {x} : ¬ (A).lt x (stop G) := by
    rintro (⟨_,⟨_,_,e⟩|⟨_,_,p,_⟩⟩|⟨_,⟨_,_,e⟩,_⟩)
    · exact R5TRSplit.apart G _ _ e.symm
    · exact p.1 rfl
    exact R5TRSplit.apart G _ _ e.symm
  by_cases l : R.S j < totalAt R (f.p.stateAt s)
  · have b : j < R.S j := by rw [R.s]; exact R.M.lt_next _
    rw [if_pos (b.trans l),if_pos l] at lt
    rcases lt with ⟨⟨_,_,a⟩,_⟩|⟨_,_,c⟩
    · exact R5TRSplit.apart G _ _ a
    exact (validRow facts (f.p.valid s) j).2.2.2 l ((nativeAt f _ _).mp ((tagLt G (alphabet f) _ _ _).mp c))
  rw [if_neg l] at lt
  exact last lt

include f in
theorem compareLow (x y : M.N) : Simple (numCtx M) (Compare R x y) := by
  have i := num (numId M)
  have a (z : M.N) := locLow f (Local.Num.const z) i
  have b (z : M.N) : Local.Num (numCtx M) (suffix R z) := by
    unfold suffix part
    rw [←f.p.pack]
    exact appLow (R:=R) (program_pr R5TRSplit.pr_portion)
      ((Local.Num.const _).pair G ((a z).pair G (Local.Num.const _)))
  unfold Compare Before
  rw [←f.p.pack]
  exact ((a x).eq (a y)).and ((appLow (R:=R) (program_pr pr_cmpPair) ((b x).pair G (b y))).eq (Local.Num.const _))

theorem strict (facts : Facts M) (a : Row f s u) (b : Row f t v)
    (lt : Before R (f.p.stateAt s) (f.p.stateAt t)) : (words G (alphabet f)).lt u v := by
  let x := f.p.stateAt s
  let y := f.p.stateAt t
  have h := f.p.valid s
  have k := f.p.valid t
  have start : Compare R x y G.zero := by
    have l := validRow facts h R.zero
    have r := validRow facts k R.zero
    rw [Ground.zero,f.p.zero]
    exact ⟨l.1.trans r.1.symm,by rw [l.2.1,r.2.1]; exact lt⟩
  by_contra bad
  have run : ∀ i, Compare R x y i ∧ Words.same G u v i := by
    have low : Simple (numCtx M) (fun i => Compare R x y i ∧ Words.same G u v i) :=
      (compareLow f x y).and (Words.sameLow G (Real.const _) (Real.const _) (num (numId M)))
    refine G.induction low ⟨start,fun _ e => (G.ar.zero _ e).elim⟩ ?_
    rintro i ⟨c,pre⟩
    obtain ⟨iy,w⟩ := descent facts h k i c
    have bx := b i
    rw [field,if_pos iy] at bx
    have ax := a i
    rw [field] at ax
    by_cases ix : i < totalAt R x
    · rw [if_pos ix] at ax
      rcases w ix with l|⟨e,d⟩
      · apply False.elim
        apply bad
        refine ⟨i,pre,?_⟩
        rw [ax,bx]
        exact .inr ⟨⟨_,used f facts ix,rfl⟩,⟨_,used f facts iy,rfl⟩,_,_,(nativeAt f _ _).mpr l,rfl,rfl⟩
      refine ⟨by rw [Ground.succ,f.p.succ]; exact d,?_⟩
      intro j q
      rcases Words.beforeNext G q with r|rfl
      · exact pre j r
      rw [ax,bx,e]
    rw [if_neg ix] at ax
    apply False.elim
    apply bad
    refine ⟨i,pre,?_⟩
    rw [ax,bx]
    exact .inl ⟨⟨_,rfl,rfl⟩,.inl ⟨_,used f facts iy,rfl⟩⟩
  exact (lt_irrefl (totalAt R y)) (descent facts h k _ (run _).1).1
end
end R5TRClosed
