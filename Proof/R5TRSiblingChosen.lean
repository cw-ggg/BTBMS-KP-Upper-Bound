import R5TRSiblingFork
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
namespace R5TRSibling
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRAssembly
open R5TRAssembly.Request (allSlots)
open R5WCode Encodable Denumerable
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {facts : Facts M} {a : Start f facts} {r : Span a} {q tok d e : M.R} {s b u j : M.N}
  {X : Type} {Γ : Ctx M X} {x y z p α β : M.R} {k l i : M.N}
open R5TRLastWord

/-- A replacement may have exactly the same exhausted body. -/
theorem paidProxy (actual : a.L = L f a.W facts) (v : Chosen G a.P r.mothers q)
    (h : r.mothers.has x) (cheap : a.P.lt x (G.col q i))
    (t : R5TRLater.Spells a x y) (g : R5TRLater.Spells a (G.col q i) z)
    (le : a.D.Lt y z ∨ y = z) : GoodAt G r.mothers x := by
  rcases le with l|rfl
  · exact R5TRPropagate.cheaper v h ((R5TRLater.compare actual h (v.1.1 _) t g).mpr l) cheap
      (fun _ _ _ _ _ _ => r.p.trans a r.top _ _ _)
  obtain ⟨w,e,k⟩ := G.change q i x
  have cmp (j) : r.mothers.has (G.col w j) := by
    by_cases a : j = i
    · rw [a,e]; exact h
    rw [k _ a]; exact v.1.1 _
  have same (j u) (read : R5TRLater.Spells a (G.col q j) u) : R5TRLater.Spells a (G.col w j) u := by
    by_cases p : j = i
    · subst j; rw [e, R5TRLater.functional read g]; exact t
    rwa [k _ p]
  have start : Stream G r.mothers.has r.mothers.lt w := by
    refine ⟨fun j => cmp j,fun j => ?_⟩
    obtain ⟨u,h₁,_⟩ := R5TRLater.total (v.1.1 (G.succ j))
    obtain ⟨z,h₂,_⟩ := R5TRLater.total (v.1.1 j)
    exact (R5TRLater.compare actual (cmp _) (cmp _) (same _ _ h₁) (same _ _ h₂)).mpr
      ((R5TRLater.compare actual (v.1.1 _) (v.1.1 _) h₁ h₂).mp (v.1.2 _))
  exact (v.2 _ start i ⟨fun _ l => k _ (by rw [R.less] at l; exact l.ne),by rwa [e]⟩).elim

theorem belowAll (actual : a.L = L f a.W facts) (v : Chosen G a.P r.mothers q)
    (p : GoodAt G r.mothers x) (t : R5TRLater.Spells a x y)
    (g : R5TRLater.Spells a (G.col q j) z) : a.D.Lt y z := by
  have smaller : ¬r.mothers.lt (G.col q (G.succ j)) x := by
    intro l
    obtain ⟨w,e,k⟩ := R5TRBooks.tail (f:=f) facts q (G.succ j)
    obtain ⟨u,h,m⟩ := R5TRReadback.cons G x w
    refine p.2 ⟨u,⟨?_,?_⟩,h⟩
    · intro n
      rcases G.ar.pred n with rfl|⟨b,rfl⟩
      · rw [h]; exact p.1
      obtain ⟨b',z,_⟩ := k b
      rw [m,z]; exact v.1.1 _
    intro n
    rcases G.ar.pred n with rfl|⟨b,rfl⟩
    · rwa [h,m,e]
    obtain ⟨b',z,z'⟩ := k b
    rw [m,m,z,z']; exact v.1.2 _
  obtain ⟨w,c,_⟩ := R5TRLater.total (v.1.1 (G.succ j))
  have down := (R5TRLater.compare actual (v.1.1 _) (v.1.1 _) c g).mp (v.1.2 j)
  have no := mt (R5TRLater.compare actual (v.1.1 _) p.1 c t).mpr smaller
  obtain ⟨n,s,e⟩ := down
  by_cases eq : y = w
  · subst y; exact ⟨_,s,e⟩
  obtain ⟨k,h,ne⟩ := Words.first G eq
  have letter {x y} (b : R5TRLater.Spells a x y) (j) : a.D.alphabet.has (G.col y j) := by
    obtain ⟨_,_,_,_,d⟩ := b
    rw [d]; exact a.D.letterMem ..
  have lt := (a.D.alphabetPaid.order.tri _ _ (letter t k) (letter c k)).resolve_right
    (fun u => u.elim ne (fun l => no ⟨_,fun _ v => (h _ v).symm,l⟩))
  rcases Words.triN G k n with l|rfl|l
  · exact ⟨k,fun _ b => (h _ b).trans (s _ (G.ar.linear.trans _ _ _ b l)),by rwa [←s k l]⟩
  · exact ⟨k,fun _ b => (h _ b).trans (s _ b),a.D.alphabetPaid.order.trans _ _ _
      (letter t k) (letter c k) (letter g k) lt e⟩
  exact ⟨n,fun _ b => (h _ (G.ar.linear.trans _ _ _ b l)).trans (s _ b),by rwa [h n l]⟩

/-- Any old-row surrogate of at most the sibling's cost, with body at
most the host's, is below the entire chosen stream. -/
theorem siblingProxy (actual : a.L = L f a.W facts)
    (price : a.P = R5TRPrice.price f a.W a.F a.w) (v : Chosen G a.P r.mothers q)
    (eq : G.col (G.col q i) G.zero = mother G s b d)
    (lk : Link R (f.p.stateAt s) u b)
    (h : r.mothers.has x) (c : R5TRPrice.cost f x ≤ R5TRPrice.size R (f.p.stateAt s) u)
    (t : R5TRLater.Spells a x y) (g : R5TRLater.Spells a (G.col q i) z)
    (le : a.D.Lt y z ∨ y = z) :
    GoodAt G r.mothers x ∧ ∀ j, r.mothers.lt x (G.col q j) := by
  have lt : a.P.lt x (G.col q i) := by
    rw [price]; left
    rw [R5TRPrice.costAt f eq]
    exact c.trans_lt (R5TRPrice.step facts ((step_iff f facts _ _ _).mpr lk))
  have good := paidProxy actual v h lt t g le
  refine ⟨good,fun j => ?_⟩
  obtain ⟨w,r,_⟩ := R5TRLater.total (v.1.1 j)
  exact (R5TRLater.compare actual h (v.1.1 _) t r).mpr (belowAll actual v good t r)
end
end R5TRSibling
