import R5TRClosedListTransfer
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosedList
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
open R5TRClosed (shape key pr_norm pool compareAt record firstPool)
open R5TRSplit (count owner leftEnd rightEnd piece readCol parentAt)
open R5TRTerminal (Body Children selected)
open R5TRAssembly (Start)

variable {H J a b s t : M.N}

def Matched (R : RawModel M.pred) (a H b J i : M.N) :=
  i < count R a H ∧ i < count R b J ∧ leftEnd R a H i = leftEnd R b J i ∧
    norm R a (piece R a H i) = norm R b (piece R b J i)

include f in
theorem posLow (a H : M.N) {i : X → M.N} (v : Local.Num Γ i) :
    Local.Num Γ (fun j => leftEnd R a H (i j)) := by
  unfold leftEnd startAt
  rw [←f.p.pack]
  exact appLow (R:=R) (program_pr R5TRSplit.pr_place) ((Local.Num.const _).pair G v)

include f in
theorem normLow (a H : M.N) {i k : X → M.N} (v : Local.Num Γ i) (w : Local.Num Γ k) :
    Local.Num Γ (fun j => norm R a (part R H (leftEnd R a H (i j)) (k j))) := by
  have t := posLow f a H v
  unfold norm part
  rw [←f.p.pack]
  exact appLow (R:=R) (program_pr pr_norm) ((Local.Num.const _).pair G
    (appLow (R:=R) (program_pr R5TRSplit.pr_portion) ((Local.Num.const _).pair G (t.pair G w))))

include f in
theorem matchedLow (a H b J : M.N) : Simple (numCtx M) (Matched R a H b J) := by
  have u := num (numId M)
  have v (a H) : Local.Num (numCtx M) (fun i => norm R a (piece R a H i)) := by
    unfold piece rightEnd
    rw [←f.p.succ]
    exact normLow f a H u (posLow f a H (u.next G))
  unfold Matched
  simp only [←R.less]
  exact (u.lt (Local.Num.const _)).and ((u.lt (Local.Num.const _)).and
    (((posLow f a H u).eq (posLow f b J u)).and ((v a H).eq (v b J))))

include f in
theorem alignedLow (a H b J : M.N) : Simple (numCtx M) (Aligned R a H b J) := by
  have u := num (numId M)
  have v (a H) : Local.Num (numCtx M) (rest R a H) := normLow f a H u (Local.Num.const _)
  unfold Aligned Before
  rw [←f.p.pack]
  exact ((posLow f a H u).eq (posLow f b J u)).and
    ((appLow (R:=R) (program_pr pr_cmpPair) ((v a H).pair G (v b J))).eq (Local.Num.const _))

def Difference (R : RawModel M.pred) (a H b J i : M.N) :=
    (∀ j, j < i → Matched R a H b J j) ∧ i < count R b J ∧ leftEnd R a H i = leftEnd R b J i ∧
    (i = count R a H ∨ i < count R a H ∧
      Before R (norm R a (piece R a H i)) (norm R b (piece R b J i)))

include f in
theorem find (facts : Facts M) (start : Aligned R a H b J R.zero) (rules : ∀ i, Rule R a H b J i) :
    ∃ i, Difference R a H b J i := by
  obtain ⟨i,g,mn⟩ := leastNumber G (matchedLow f a H b J).neg
    ⟨count R a H,fun h => (lt_irrefl _) h.1⟩
  have pre (j) (l : j < i) : Matched R a H b J j := by
    exact Classical.byContradiction (mn _ (by rw [R.less]; exact l))
  have run : ∀ j, ¬ i < j → Aligned R a H b J j := by
    have low : Simple (numCtx M) (fun j => ¬ i < j → Aligned R a H b J j) := by
      have n := (Local.Num.const i).lt (num (numId M))
      simp only [R.less] at n
      exact n.neg.imp (alignedLow f a H b J)
    refine G.induction low (fun _ => by rw [Ground.zero,f.p.zero]; exact start) ?_
    intro j ih le
    have lt : j < i := by
      rw [Ground.succ,f.p.succ,R.s] at le
      exact (R.M.next _ _).mp (not_lt.mp le)
    obtain ⟨x,_,_,e⟩ := pre j lt
    rcases (rules j (ih (not_lt.mpr lt.le))).2 x with l|⟨_,t⟩
    · rw [e] at l
      exact ((laws R facts _ R.zero R.zero).1 l).elim
    rw [Ground.succ,f.p.succ]; exact t
  have u := run i (lt_irrefl _)
  obtain ⟨y,z⟩ := rules i u
  refine ⟨i,pre,y,u.1,?_⟩
  rcases lt_trichotomy i (count R a H) with h|h|h
  · rcases z h with l|⟨e,_⟩
    · exact .inr ⟨h,l⟩
    exact (g ⟨h,y,u.1,e⟩).elim
  · exact .inl h
  exact ((lt_irrefl _) (pre _ h).1).elim

variable {f}
/-- Only physical closure is needed. No choice of a bad stream and no
    ordering assumption on a child alphabet occurs in this result. -/
theorem firstDiff (facts : Facts M) (h : Closed f s a) (k : Closed f t b)
    (l : (pool f).lt (record G s a) (record G t b)) :
    ∃ i, Difference R a (trunk R (f.p.stateAt s) a) b (trunk R (f.p.stateAt t) b) i := by
  have p := (compareAt f h k).mp l
  obtain ⟨_,u,_⟩ := h
  obtain ⟨_,v,_⟩ := k
  obtain ⟨x,y⟩ := initial facts (f.p.valid s) u
  obtain ⟨z,w⟩ := initial facts (f.p.valid t) v
  exact find f facts ⟨x.trans z.symm,by rw [y,w]; exact p⟩ (step facts (f.p.valid s) u b _)
end
end R5TRClosedList
