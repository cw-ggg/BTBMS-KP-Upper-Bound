import R5TRAssembly
import R5TRCursor
import R5TRDictionary
import R5TRNeighborsSplit
import R5TRPriceFamily
import R5TRLater
import R5TRClosedOuter
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace R5TRJoined
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRAssembly
open R5TRNeighbors
open R5TRSplit (Current)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {P B : Axis M} {q tok b : M.R} {n : ℕ} {S : M.F}

abbrev row (a : Start f facts) (γ : M.R) := firstPool a.W a.F f a.cmp a.H γ

structure Bounds (a : Start f facts) (P B : Axis M) (q : M.R) : Prop where
  closed : ∀ u x y, Located f q u x → ClosedPair f x y → B.has x ∧ Below G P B x y
  old : ∀ γ u x y, Located f q u x → OldPair f γ x y → (row a γ).has x → (row a γ).has y →
    Below G (R5TRPrice.price f a.W a.F a.w) (row a γ) x y

structure Reads (a : Start f facts) (B : Axis M) (q tok : M.R) : Prop where
  fresh : FreshRead a.W a.F f a.D a.L q tok
  closed : ∀ b, ¬ Current G b → fourth G b = stop G → Restores f a.D a.W a.F q tok b B
  old : ∀ b, ¬ Current G b → ∀ γ, fourth G b = oldSymbol G γ → Restores f a.D a.W a.F q tok b (row a γ)

/-- Compatibility with the stronger all-written interface. -/
theorem split (real : a.L = R5TRLastWord.L f a.W facts) (p : ClosedPool f P B)
    (bounds : ∀ q, Presentation (T f a.D (axisPaid a.W) a.F n) q → Bounds a P B q)
    (reads : ∀ q, Presentation (T f a.D (axisPaid a.W) a.F n) q → ∀ tok,
      G.edge (tokens a.W a.F) q tok → Reads a B q tok) :
    R5TRFibres.Split a.W a.F f a.D n a.bottomCmp := by
  unfold Start.bottomCmp Start.cmp
  rw [real]
  apply R5TRNeighbors.split (S:=a.H) facts a.writes a.w p (fun q r => (bounds q r).closed)
  · intro q r
    have h := (bounds q r).old
    unfold row Start.cmp at h
    rw [real] at h
    exact h
  intro q r tok t
  obtain ⟨h,k,l⟩ := reads q r tok t
  unfold row Start.cmp at l
  rw [real] at h l
  exact ⟨h,fun b u => ⟨k b u,l b u⟩⟩

/-- Pulling back the good part gives the transitivity and the no-bad branch of `Start.Old`. -/
theorem oldAt (d : B.Defined) (tr : R5TRReadback.Transitive B)
    (cmp : Restores f a.D a.W a.F q tok b B)
    (cover : ∀ t, (a.alphabet q tok).Used b t → ∃ x, Located f q t x ∧ GoodAt G B x) :
    a.Old (a.alphabet q tok) b := by
  let A := pull G B (Located f q)
  have good := pullGood G B _ a.w d (locatedLow f q)
  have paid : ¬ Bad G A := by
    rintro ⟨u,h⟩
    exact (good _ (h.1 G.zero)).2 ⟨u,h,rfl⟩
  refine ⟨A,pullLow G B _ d (locatedLow f q),?_,?_,fun t h => ⟨cover t h,.inl paid⟩⟩
  · rintro x y t u ht hu ⟨i,l⟩ z w j k g h
    obtain ⟨e,s⟩ := (R5TRSplit.represents facts a.w).mp ht
    obtain ⟨v,r⟩ := (R5TRSplit.represents facts a.w).mp hu
    exact cmp x y t u z w e v s r j k g.1 h.1 i l
  rintro t u v _ ⟨w,k,h⟩ _ l r x y j o g i
  exact tr x w y g.1 h.1 i.1 (l x w j k g h) (r w y k o h i)

/-- The assembly needs bounds only for this selected presentation. -/
theorem pieces (p : ClosedPool f P B) (inc : ∀ x, M.upper x S → M.upper x a.U)
    (r : a.Offers n S q) (t : G.edge (tokens a.W a.F) q tok)
    (h : Bounds a P B q) (k : Reads a B q tok) : a.Pieces q tok := by
  refine ⟨neighbors facts a.writes (a.lift inc r).1,?_,fun _ _ e => firstComparison facts a.w e k.fresh⟩
  intro b _ past
  by_cases used : ∃ u, (a.alphabet q tok).Used b u
  · obtain ⟨u,z⟩ := used
    obtain ⟨_,_,_,_,e⟩ := recover facts a.writes a.w t past z
    rcases e with ⟨symbol,_⟩|⟨γ,symbol,_⟩
    · apply oldAt p.defined p.trans (k.closed b past symbol)
      intro v hv
      obtain ⟨x,y,l,c,⟨_,xy⟩|⟨_,a',_⟩⟩ := recover facts a.writes a.w t past hv
      · obtain ⟨m,g⟩ := h.closed v x y l xy
        exact ⟨x,l,paidBy p.defined p.trans p.paid p.sub p.rate m c g⟩
      exact (R5TRSplit.apart G _ _ (symbol.symm.trans a')).elim
    exact oldAt (poolDefined a.w _ _ _) (poolTrans facts a.tails _ _) (k.old b past γ symbol)
      (fun v => oldPay facts a.writes a.w t a.tails past symbol (h.old γ v))
  exact ⟨B,p.defined,fun x _ u _ e _ _ => (used ⟨u,x,e⟩).elim,p.trans,fun u e => (used ⟨u,e⟩).elim⟩
end
end R5TRJoined
