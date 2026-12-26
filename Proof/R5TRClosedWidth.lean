import R5TRClosedOrder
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
open R5TRAssembly (Start Page)
open R5TRFibres (Static axis)
open R5TRPropagate (Window event limit Table)
open R5TRBooks (col pos Tag domain domainAt memHead writtenTag unique)
variable {f} {facts : Facts M} (A : Start f facts) {x y u v : M.R} {s a b c : M.N}
local notation "freeName" => free G (G.numeral G.zero)
local notation "initial" => event G G.zero false
open R5TRSplit (width owner root)

abbrev spanAt (f : Frame path R) (s a : M.N) := R5TRSplit.width R (trunk R (f.p.stateAt s) a)

def SpanOf (f : Frame path R) (x : M.R) (n : M.N) :=
  ∃ s a, x = record G s a ∧ spanAt f s a = n

variable (f)
theorem spanOfLow {x : X → M.R} {n : X → M.N} (r : Real Γ x) (t : Local.Num Γ n) :
    Simple Γ (fun w => SpanOf f (x w) (n w)) := by
  refine exN ?_
  intro _ _ _ i _ s
  refine exN ?_
  intro _ _ _ j _ a
  let y := num (j.num s)
  let b := num a
  let p := i.trans j
  refine ((r.comp p).eq (motherLow G y b (Real.const _))).and ?_
  have z := appLow (R:=R) (program_pr R5TRLastWord.pr_level) ((f.stateLow y).pair G b)
  have l := appLow (R:=R) Raw.PR.id.right b
  have v := appLow (R:=R) (program_pr R5TRSplit.pr_lead) (appLow (R:=R) (program_pr pr_source) (z.pair G l))
  have u := appLow (R:=R) (program_pr R5TRLastWord.pr_boundary) (z.pair G (l.pair G v))
  have c := appLow (R:=R) (program_pr R5TRSplit.pr_portion) (z.pair G ((l.next G).pair G u))
  unfold spanAt R5TRSplit.width R5TRLastWord.trunk part R5TRLastWord.untilAt R5TRSplit.parentAt R5TRSplit.readCol R5TRLastWord.levelAt
  rw [←f.p.pack,←f.p.succ]
  exact (appLow (R:=R) (program_pr R5TRTrack.pr_width) c).eq (t.comp p)

open scoped Classical in
def breadth (x : M.R) := if h : ∃ n, SpanOf f x n then h.choose else G.zero

theorem breadthAt (s a : M.N) : breadth f (record G s a) = spanAt f s a := by
  have p : ∃ n, SpanOf f (record G s a) n := ⟨_,s,a,rfl,rfl⟩
  rw [breadth,dif_pos p]
  obtain ⟨_,_,e,u⟩ := p.choose_spec
  obtain ⟨rfl,rfl,_⟩ := motherInj e
  exact u.symm

theorem breadthLow {x : X → M.R} (r : Real Γ x) : Local.Num Γ (fun w => breadth f (x w)) := by
  constructor
  intro _ _ π i j t
  have h := r.comp i
  refine ((spanOfLow f h (num t)).or ((Simple.neg (exN (R:=fun w n => SpanOf f (x (π w)) n)
    (fun _ m _ a => spanOfLow f (h.comp m) (num a)))).and ((Local.Num.const G.zero).eq (num t)))).congr ?_
  intro w
  constructor
  · rintro (⟨s,a,e,v⟩|⟨e,v⟩)
    · exact (congrArg (breadth f) e).trans ((breadthAt f s a).trans v)
    rw [breadth,dif_neg e]; exact v
  intro e
  rw [←e,breadth]
  split
  · next u => exact .inl u.choose_spec
  next u => exact .inr ⟨u,rfl⟩

variable (W : Window G)

def short : Axis M where
  has := (pool f).has
  lt x y := breadth f x < breadth f y ∨ breadth f x = breadth f y ∧ W.signs.lt x y

/-- Minimize the physical width first, then the given signs at that width. -/
theorem shortPaid : Paid (short f W) := by
  have p := W.well
  have all (x) : W.signs.has x := rfl
  have low : Unary (M:=M) (pool f).has := (R5TRTerminal.closedLow f (closedCmp f)).has
  constructor
  · constructor
    · exact low
    intro _ _ _ _ a b
    simp only [short,←R.less]
    have u := breadthLow f (real a)
    have v := breadthLow f (real b)
    exact (u.lt v).or ((u.eq v).and (p.low.lt a b))
  · constructor
    · intro x _ l
      exact l.elim (lt_irrefl _) (fun h => p.order.irrefl _ (all x) h.2)
    · intro x y z _ _ _ a b
      rcases a with a|⟨a,r⟩ <;> rcases b with b|⟨b,t⟩
      · exact .inl (a.trans b)
      · exact .inl (a.trans_eq b)
      · exact .inl (a.trans_lt b)
      exact .inr ⟨a.trans b,p.order.trans _ _ _ (all x) (all y) (all z) r t⟩
    intro x y _ _
    rcases lt_trichotomy (breadth f x) (breadth f y) with l|e|l
    · exact .inl (.inl l)
    · rcases p.order.tri _ _ (all x) (all y) with b|h|b
      · exact .inl (.inr ⟨e,b⟩)
      · exact .inr (.inl h)
      exact .inr (.inr (.inr ⟨e.symm,b⟩))
    exact .inr (.inr (.inl l))
  rintro D ⟨x,h,d⟩
  let ok (y : M.R) := (pool f).has y ∧ M.upper y D
  have low : Unary (M:=M) ok := fun y => (low y).and (Simple.elem y (Term.const _))
  have g : Simple (numCtx M) (fun i => ∃ y, ok y ∧ breadth f y = i) := by
    refine exR ?_
    exact fun _ r _ y => (low y).and ((breadthLow f (real y)).eq (num (r.num (numId M))))
  obtain ⟨n,⟨u,k,e⟩,min⟩ := leastNumber G g ⟨_,x,⟨h,d⟩,rfl⟩
  obtain ⟨Y,t⟩ := unary_family G.low (P:=fun y => ok y ∧ breadth f y = n)
    (fun y => (low y).and ((breadthLow f (real y)).eq (Local.Num.const _)))
  obtain ⟨y,_,v,r⟩ := p.wf Y ⟨u,all _,(t _).mpr ⟨k,e⟩⟩
  obtain ⟨⟨b,c⟩,eq⟩ := (t _).mp v
  refine ⟨y,b,c,?_⟩
  rintro z hz (l|⟨l,a⟩) dz
  · exact min (breadth f z) (by rw [R.less]; exact l.trans_eq eq) ⟨z,⟨hz,dz⟩,rfl⟩
  exact r _ (all z) a ((t _).mpr ⟨⟨hz,dz⟩,l.trans eq⟩)

variable {f W} {q : M.R}

theorem shortChosen : ∃! q, Chosen G (short f A.W) (pool f) q :=
  chooseBad G _ _ (shortPaid f A.W) (R5TRTerminal.closedLow f _) (fun _ h => h) (badClosed f facts A.w)

/-- Restrict the physical construction to one width-minimal stream. -/
def onSigns (d : Body G (R5TRTerminal.selected G (pool f) (shortChosen A).choose) (firstPool A))
    (h : Chosen G A.W.signs (pool f) q) :
    Body G (R5TRTerminal.selected G (pool f) q) (firstPool A) :=
  reindex facts h.1 (shortChosen A).choose_spec.1.1 d

include facts in
theorem shorter (cl : Closed f s a) {i : M.N}
    (rank : i < total R (owner R a) (trunk R (f.p.stateAt s) a)) :
    let H := trunk R (f.p.stateAt s) a
    let b := physicalAddr R a (root R a H i)
    breadth f (record G s b) < breadth f (record G s a) := by
  obtain ⟨c,r,_⟩ := cl
  dsimp only
  rw [breadthAt,breadthAt,spanAt,spanAt]
  change R5TRSplit.width R (trunk R (f.p.stateAt s) (subAddr R a _ i)) < _
  rw [(shape facts (f.p.valid s) a c i r).2 rank]
  have sub (H l u : M.N) (lt : l < R5TRSplit.width R H) :
      R5TRSplit.width R (part R H (R.S l) u) < R5TRSplit.width R H := by
    have t := transfer facts R (P:=fun B z =>
      let x := B.left z
      let j := B.left (B.right z)
      j < R5TRSplit.width B x → R5TRSplit.width B (part B x (B.S j) (B.right (B.right z))) < R5TRSplit.width B x)
      (by dsimp only; track_pr) (by
        intro z
        dsimp only [R5TRSplit.width,part]
        action_std
        rw [R5TRSplit.portion,TBMSY.Band.list_columns,List.length_drop,List.length_take]
        omega) (R.pair H (R.pair l u))
    simp only [R.left_pair,R.right_pair] at t
    exact t lt
  exact sub _ _ _ ((R5TRSplit.laws R facts _ _ _ i).1 rank).1
end
end R5TRClosed
