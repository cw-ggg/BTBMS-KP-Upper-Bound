import R5TRHigherRoute
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRHigher
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres
noncomputable section
variable {M : Model} {G : Ground M}

variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {f : Frame path R} {B : Table G} {C : Run G} {n : ℕ}
  {D : Frozen G} {A : Axis M} {s t x y b : M.R}
namespace Run

/-- The very first consumption of any newly paid position in a surviving
row occurs exactly at the recorded right event, with predecessor cursor j. -/
theorem firstUse (h : Book f B C D A n) (d : C.X B C.top x) {j : M.N}
    (lo : limit R (B.columns x) ≤ j) (hi : j < R5TRTerminal.pos R (B.columns x) (grade G n)) :
    let r := C.right (C.word x j)
    C.axis.has r ∧ C.boundary r = C.word x j ∧
    (∀ t, C.axis.has t → C.axis.lt t r → C.cut t x ≤ j) ∧
    ∃ t, C.Prev t r ∧ C.cut t x = j ∧ C.cut r x = R.S j := by
  rw [←h.stop _ d] at hi
  have a := ((h.passed _ _ h.endAt d j).mp hi).resolve_left (not_lt.mpr lo) |>.2
  let r := C.right (C.word x j)
  have active (k) (hk : C.axis.has k) : C.X B k x := by
    rcases h.lastAt _ hk with rfl|e
    · exact d
    exact past h d hk e
  have old (t) (ht : C.axis.has t) (lt : C.axis.lt t r) : C.cut t x ≤ j := by
    by_contra! l
    rcases (a.test _ ht (active _ ht)).mp l with eq|g
    · exact h.paid.order.irrefl _ a.here (by change r = t at eq; rw [←eq] at lt; exact lt)
    exact h.paid.order.irrefl _ a.here (h.paid.order.trans _ _ _ a.here ht a.here g lt)
  have next := (a.test _ a.here (active _ a.here)).mpr (.inl rfl)
  obtain ⟨t,p⟩ := a.left
  have le := old _ p.1 p.2.1
  have eq := ((advance h.toClock a.here p (active _ a.here) (active _ p.1)).resolve_left
    (ne_of_gt (le.trans_lt next))).1
  rw [eq,R.s] at next
  have same := le_antisymm le (R.M.lt_next_iff.mp next)
  exact ⟨a.here,a.named,old,t,p,same,eq.trans (congrArg R.S same)⟩
end Run

open R5TRTerminal R5TRTrack R5WCode

theorem actualAdvance (facts : Facts M) {s b c j k H : M.N} (col : ColumnAt f s b c)
    (v : f.At s b j k H) (old : R5TRTerminal.pos R c (grade G n) = j)
    (e : (readings path).level H = grade G n) : j < R5TRTerminal.pos R c (grade G (n+1)) := by
  have next := G.ar.lt_succ (grade G n)
  have z : ¬M.pred lessIndex ((readings path).level H) (grade G (n+1)) → False :=
    fun h => h (e.symm ▸ next)
  rcases lt_trichotomy j (R5TRTerminal.pos R c (grade G (n+1))) with l|a|l
  · exact l
  · exact (z (head_spec f facts (g:=grade G (n+1)) ⟨c,col,a.symm,by
      rw [drop_read facts]; exact (slot_of_column R facts col j).symm.trans v⟩).2.1).elim
  rw [←old] at l
  rcases at_cursor (R:=R) facts c (grade G (n+1)) with eq|⟨p,J,u,high⟩
  · have r := rowLength f facts col v
    rw [R.less,←old] at r
    have count : program R5TRTerminal.pr_size R c = program pr_count R c := rfl
    exact (not_lt.mpr (by rw [eq,count] at l; exact l.le) r).elim
  have low := before_cursor facts l u
  have a : grade G n < grade G (n+1) := by rw [R.less] at next; exact next
  exact (high (low.trans a)).elim

open OmegaY.PTO.Sentence (num)
open Encodable
open R4Validity (enc)
open BTBMS.Closure (spxSeedH)

/-- Every external grade occurs in an actual initial column. In particular
n = 0 witnesses the physical change R₁ to R₂ without any book or selection. -/
theorem seedAdvance {p : R5TRClock.Path ((n+1)+2) G} (g : Frame p R) (facts : Facts M) :
    let b := num R.toRaw (encode inner)
    let H := num R.toRaw (encode (enc (spxSeedH 1 (n+1))))
    ∃ c, ColumnAt g G.zero b c ∧ g.At G.zero b G.zero (R.S G.one) H ∧
      (readings p).level H = grade G n ∧ R5TRTerminal.pos R c (grade G n) = G.zero ∧
      G.zero < R5TRTerminal.pos R c (grade G (n+1)) := by
  obtain ⟨_,_,c,_,col,_⟩ := initialSteps g facts
  obtain ⟨_,_,_,v,e,_⟩ := g.seed facts
  have low : R5TRTerminal.pos R c (grade G n) = G.zero := by
    apply le_antisymm
    · apply le_of_not_gt
      intro lt
      have a := before_cursor facts lt ((slot_of_column R facts col _).symm.trans v)
      change (R5TRRank.level.get G.ar.raw _) = grade G n at e
      rw [R5TRRank.level.agree G.ar.raw R.toRaw] at e
      exact (ne_of_lt a) e
    rw [show G.zero = 0 from g.p.zero.trans R.z]; exact R.M.zero _
  exact ⟨_,col,v,e,low,actualAdvance facts col v low e⟩

open OmegaY.PTO.Gap.SetTree (Term)
open Join

omit [LinearOrder M.N] [Zero M.N] in
/-- The first positive key of a selected mother genuinely supplies both cuts
of the singleton threshold. The alphabet need not yet be known well ordered. -/
theorem singleton {L H : Axis M} (v : H.has x) :
    ∃ w, G.col w G.zero = embed G (embed G x) ∧ (∀ i, i ≠ G.zero → G.col w i = stop G) ∧
      IsRight G (cuts G L H) (tick G w true) ∧
      Adj (cuts G L H) (tick G w false) (tick G w true) ∧
      ∃ u, Push G (sum G (point G) (sum G L H)) (stop G) u (embed G (embed G x)) w := by
  let a := embed G (embed G x)
  obtain ⟨w,d⟩ := G.of_bits (P:=fun i j => (i = G.zero ∧ M.lower j a) ∨
      (i ≠ G.zero ∧ M.lower j (stop G))) (fun i j =>
        ((Simple.eq i (Term.const _)).and (Simple.mem j (Term.const _))).or
          ((Simple.eq i (Term.const _)).neg.and (Simple.mem j (Term.const _))))
  have head : G.col w G.zero = a := M.real_ext fun j => by simp only [d,ne_eq,not_true_eq_false,
    false_and,true_and,or_false]
  have rest (i) (e : i ≠ G.zero) : G.col w i = stop G :=
    M.real_ext fun j => by simp [d,e]
  have word : (words G (sum G L H)).has w := by
    refine ⟨?_,?_,G.one,rest _ (G.ar.succ_ne _)⟩
    · intro i
      by_cases z : i = G.zero
      · rw [z,head]; exact rhs _ (rhs _ v)
      rw [rest _ z]; exact lhs _ (show (point G).has _ from rfl)
    intro i j e
    rw [rest _ (show j ≠ G.zero from fun eq => G.ar.zero _ (eq ▸ e))]
    by_cases z : i = G.zero
    · rw [z,head]; exact fun l => back l
    rw [rest _ z]; exact fun l => (unlow l).1 rfl
  have hit : involves G H w := ⟨_,_,v,head⟩
  obtain ⟨u,o⟩ := G.of_bits (P:=fun _ j => M.lower j (stop G))
    (fun _ j => Simple.mem j (Term.const _))
  refine ⟨w,head,rest,.atWord word hit,(paired (G:=G) (A:=R5TRClock.filter
    (words G (sum G L H)) (involves G H)) (q:=w) ⟨word,hit⟩).leftSide _,u,G.zero,
    ⟨fun _ l => (G.ar.zero _ l).elim,?_⟩,head,fun j l => rest _ (fun eq => G.ar.zero _ (eq ▸ l))⟩
  rw [head,show G.col u G.zero = stop G from M.real_ext (o G.zero)]
  exact cross (show (point G).has _ from rfl) (rhs L v)
end
end R5TRHigher
