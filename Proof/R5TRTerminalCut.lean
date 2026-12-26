import R5TRAlignment

/-! Physical entrance cuts on the original root row. -/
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

def cursor (g : ℕ) (l : List Entry) : ℕ :=
  l.foldr (fun e n => if R5TRRank.grade e.2 < g then n+1 else 0) 0

open Primrec in
theorem pr_cursor : Primrec (fun p : Column × ℕ => cursor p.2 p.1.entries) :=
  Primrec.list_foldr (h := fun p z => if R5TRRank.grade z.1.2 < p.2 then z.2+1 else 0)
    (pr_entries.comp fst) (const 0) (.mk (Primrec.ite (Primrec.nat_lt.comp
      (R5TRRank.grade_pr.comp (snd.comp (fst.comp snd))) (snd.comp fst))
      (Primrec.succ.comp (snd.comp snd)) (const 0)))

theorem cursor_spec (g : ℕ) (l : List Entry) :
    (cursor g l = l.length ∨ ∃ e, l[cursor g l]? = some e ∧ ¬R5TRRank.grade e.2 < g) ∧
    ∀ i e, i < cursor g l → l[i]? = some e → R5TRRank.grade e.2 < g := by
  induction l with
  | nil => exact ⟨.inl rfl,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | cons a l ih =>
    by_cases h : R5TRRank.grade a.2 < g
    · have eq : cursor g (a :: l) = cursor g l + 1 := if_pos h
      rw [eq]
      constructor
      · rcases ih.1 with b|⟨e,b,c⟩
        · exact .inl (congrArg Nat.succ b)
        exact .inr ⟨e,b,c⟩
      rintro (_|i) e b c
      · obtain rfl := Option.some.inj c
        exact h
      exact ih.2 i e (Nat.lt_of_succ_lt_succ b) c
    have eq : cursor g (a :: l) = 0 := if_neg h
    rw [eq]
    exact ⟨.inr ⟨a,rfl,h⟩, fun _ _ b => (Nat.not_lt_zero _ b).elim⟩

open Primrec in
theorem pr_size : Primrec (fun c : Column => c.entries.length) :=
  Primrec.list_length.comp pr_entries

variable {M : Model} {m : ℕ} {G : Ground M} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}

def pos (R : RawModel M.pred) (c g : M.N) := program pr_cursor R (R.pair c g)

theorem at_cursor (facts : Facts M) (c g : M.N) :
    pos R c g = program pr_size R c ∨ ∃ k H,
      program pr_rAt R (R.pair (program pr_entries R c) (pos R c g)) = R.S (R.pair k H) ∧
      ¬ R5TRRank.level.get R.toRaw H < g := by
  let v := Raw.PR.id.left
  let d := Raw.PR.id.right
  have j := (program_pr pr_cursor).comp v
  have read := (program_pr pr_rAt).comp (((program_pr pr_entries).comp v.left).pair j)
  have law := (j.eq ((program_pr pr_size).comp v.left)).or
    ((read.eq d.succ).and ((R5TRRank.level.pr.comp d.right).lt v.right).neg)
  obtain ⟨w,t⟩ := transferEx facts R law (by
    intro z
    have h := (cursor_spec (U.right z) (ofNat Column (U.left z)).entries).1
    rcases h with b|⟨⟨k,H⟩,b,r⟩
    · refine ⟨0, .inl ?_⟩
      track_std
      simp only [lPair,unpair (α:=Column) (β:=ℕ),ofNat_nat,b]
    refine ⟨Nat.pair k (encode H), .inr ?_⟩
    simp only [R5TRRank.Reader.exact,R5TRRank.rank,rPair]
    track_std
    simp only [lPair,unpair (α:=Column) (β:=ℕ),ofNat_nat,b]
    exact ⟨rfl,r⟩) (R.pair c g)
  simp only [R.left_pair,R.right_pair] at t
  exact t.imp_right fun h => ⟨R.left w,R.right w,by rw [R.pair_unpair]; exact h⟩

theorem before_cursor (facts : Facts M) {c g i k H : M.N} (b : i < pos R c g)
    (a : program pr_rAt R (R.pair (program pr_entries R c) i) = R.S (R.pair k H)) :
    R5TRRank.level.get R.toRaw H < g := by
  let v := Raw.PR.id.left.left
  let i₀ := Raw.PR.id.left.right
  let d := Raw.PR.id.right
  have read := (program_pr pr_rAt).comp (((program_pr pr_entries).comp v.left).pair i₀)
  have law := (i₀.lt ((program_pr pr_cursor).comp v)).imp
    ((read.eq d.succ).imp ((R5TRRank.level.pr.comp d.right).lt v.right))
  have t := transfer facts R law (by
    intro z
    simp only [R5TRRank.Reader.exact,R5TRRank.rank]
    track_std
    rw [unpair (α:=Column) (β:=ℕ),ofNat_nat,some_iff,unpair (α:=ℕ) (β:=TBMS.Native.Expr)]
    exact (cursor_spec _ _).2 _ _) (R.pair (R.pair (R.pair c g) i) (R.pair k H))
  simp only [R.left_pair,R.right_pair] at t
  exact t b a

variable (f : Frame path R)
def ColumnAt (i a c : M.N) := program pr_column R (R.pair (f.p.stateAt i) a) = R.S c

def Head (g i a j k H : M.N) := ∃ c, ColumnAt f i a c ∧ pos R c g = j ∧
  program pr_first R (program pr_drop R (R.pair j (program pr_entries R c))) = R.S (R.pair k H)

theorem drop_read (facts : Facts M) (R : RawModel M.pred) (l j : M.N) :
    program pr_first R (program pr_drop R (R.pair j l)) = program pr_rAt R (R.pair l j) := by
  have law := ((program_pr pr_first).comp (program_pr pr_drop)).eq
    ((program_pr pr_rAt).comp (Raw.PR.id.right.pair Raw.PR.id.left))
  have h := transfer facts R law (by
    intro z
    track_std
    rw [unpair (α:=ℕ) (β:=List Entry),ofNat_nat,List.head?_drop]) (R.pair j l)
  rwa [R.left_pair,R.right_pair] at h

theorem end_read (facts : Facts M) (R : RawModel M.pred) (c : M.N) :
    program pr_rAt R (R.pair (program pr_entries R c) (program pr_size R c)) = R.zero := by
  have law := ((program_pr pr_rAt).comp ((program_pr pr_entries).pair (program_pr pr_size))).eq Raw.PR.zero
  exact transfer facts R law (by
    intro z
    track_std
    rw [List.getElem?_eq_none (by exact le_rfl)]
    rfl) c

theorem head_spec (facts : Facts M) {g i a j k H : M.N} (h : Head f g i a j k H) :
    f.At i a j k H ∧ ¬M.pred lessIndex ((readings path).level H) g ∧
    ∀ l p J, M.pred lessIndex l j → f.At i a l p J → M.pred lessIndex ((readings path).level J) g := by
  obtain ⟨c,hc,rfl,s⟩ := h
  rw [drop_read facts] at s
  have atj := slot_of_column R facts hc (pos R c g)
  rw [s] at atj
  refine ⟨atj,?_,?_⟩
  · change ¬M.pred lessIndex (R5TRRank.level.get G.ar.raw H) g
    rw [R5TRRank.level.agree G.ar.raw R.toRaw,R.less]
    rcases at_cursor (R:=R) facts c g with e|⟨y,J,p,v⟩
    · rw [e,end_read facts,←f.p.succ,←f.p.zero] at s
      exact (G.ar.succ_ne _ s.symm).elim
    have t := congrArg R.right (R.succ_injective (s.symm.trans p))
    rw [R.right_pair,R.right_pair] at t
    rw [t]; exact v
  intro l p J b v
  change M.pred lessIndex (R5TRRank.level.get G.ar.raw J) g
  rw [R5TRRank.level.agree G.ar.raw R.toRaw,R.less]
  rw [R.less] at b
  exact before_cursor facts b ((slot_of_column R facts hc l).symm.trans v)

theorem exhausted (facts : Facts M) (hm : 2 ≤ m) {i a c : M.N} (e : ColumnAt f i a c) :
    pos R c (OmegaY.PTO.Sentence.num G.ar.raw m) = program pr_size R c := by
  rcases at_cursor (R:=R) facts c (OmegaY.PTO.Sentence.num G.ar.raw m) with h|⟨k,H,b,l⟩
  · exact h
  have v : f.At i a _ k H := (slot_of_column R facts e _).trans b
  have q := cap path facts i (addr R a (pos R c (OmegaY.PTO.Sentence.num G.ar.raw m)))
  rw [f.actual facts v] at q
  have eq : OmegaY.PTO.Sentence.num G.ar.raw m = G.ar.raw.S (OmegaY.PTO.Sentence.num G.ar.raw (m-1)) := by
    cases m with
    | zero => omega
    | succ n => rfl
  have r := not_not.mp (mt (G.ar.succ _ _).mp q)
  change M.pred lessIndex (R5TRRank.level.get G.ar.raw H) _ at r
  rw [R5TRRank.level.agree G.ar.raw R.toRaw,R.less,←eq] at r
  exact (l r).elim

end
end R5TRTerminal
