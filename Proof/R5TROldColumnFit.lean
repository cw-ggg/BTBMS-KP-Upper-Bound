import R5TROldColumnRoute
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TROldColumn
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRFibres R5TRNeighbors
open R5TRPropagate (Window event Register)
open R5TRBooks (Picked InUnion Rule cells names namesPaid read domainAt memHead writtenTag)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {W : Window G} {F C S : M.F} {P : Axis M} {x y A tag : M.R} {s L U i : M.N}
local notation "start₀" => event G G.zero false
open R5TRPrice (diffAdd nameLt shiftStrict Legal noBeforeStop decompose)
open R5TRSplit (raw)
open R5TRPhysicalCover (Fits aligns pr_size)
variable (facts : Facts M) {r a n k l i N : M.N} {γ u v z b : M.R}
local notation "D₀" => frozen W f facts
local notation "dist" => sub R (program pr_number R r) (program pr_number R a)

/-- The two logs have equal length and agree at every referenced parent.
The endpoints themselves are different, so `Ancestor` would be wrong. -/
theorem pairedLookup (chart : Chart G (axis W) (Update f) F) (pair : OldPair f γ x y)
    (dx : M.upper x (R5TRBooks.domain W F f)) :
    (D₀).data (G.col x G.zero) = (D₀).data (G.col y G.zero) := by
  obtain ⟨s,L,U,A,j,k,H,i,r,J,E,B,D,V,log,_,_,l,rfl,_,_,p,h,last',sig,ex,ey⟩ := pair
  rw [←last'] at ex
  have lx := (actualLog chart dx ex).1
  have ly := log.prefix ((R.M.next _ _).mpr l) p
  rw [←p.1 _ le_rfl] at ey
  have sigs (m) (hm : m < R.M.S r) : G.col B m = G.col V m := by
    rw [p.2 _ hm]
    rcases R.M.cleave hm with g|rfl
    · exact h.2 _ g
    exact sig
  have same (m) (hm : m < R.M.S r) : R.M.atIndex E m = R.M.atIndex D m :=
    (h.1 m (R.M.lt_next_iff.mp hm)).trans (p.1 _ hm.le).symm
  have refs (k d) : Ref f (G.col x G.zero) k d ↔ Ref f (G.col y G.zero) k d := by
    constructor
    · rintro ⟨_,_,_,_,m,e,_,t,rfl,rfl⟩
      obtain ⟨rfl,_,g⟩ := motherInj (ex.symm.trans e)
      obtain ⟨rfl,rfl,rfl⟩ := dataInj g
      exact ⟨_,_,_,_,m,ey,ly,t,by rw [same m t],(sigs _ t).symm⟩
    rintro ⟨_,_,_,_,m,e,_,t,rfl,rfl⟩
    obtain ⟨rfl,_,g⟩ := motherInj (ey.symm.trans e)
    obtain ⟨rfl,rfl,rfl⟩ := dataInj g
    exact ⟨_,_,_,_,m,ex,lx,t,by rw [same m t],sigs _ t⟩
  have use (b) : All W f b ((D₀).data b) :=
    ((binary_family G (allLow W f)).choose_spec b _).mp ((D₀).single b).choose_spec.1
  apply (allSingle W f facts _).unique (use (G.col x G.zero))
  unfold All R5TRFibres.Query
  simp only [refs]
  exact use _

-- Adapt the token and insertion arguments of R5TRPricePromote and
-- R5TRPriceFit to equal lookups on two different final links.
theorem pairPromote (smaller : program pr_number R a < program pr_number R r)
    (same : (D₀).data (G.col x G.zero) = (D₀).data (G.col y G.zero)) (n i : M.N) :
    let u := (D₀).letter R (G.col x G.zero) r n i
    let v := (D₀).letter R (G.col y G.zero) a n i
    R5TRPrice.shift G R dist u v ∨ R5TRPrice.shift G R dist u u ∧ (D₀).alphabet.lt u v := by
  have lt := smaller
  have bound : R.S (program pr_number R a) ≤ R.S (program pr_number R r) := by
    rw [R.s]; exact (R.M.next _ _).mpr (lt.trans (R.M.lt_next _))
  unfold Frozen.letter
  dsimp only
  split
  · exact .inl (.inl ⟨_,rfl,rfl⟩)
  split
  · exact .inl (.inr ⟨_,_,rfl,rfl,.inl ⟨_,rfl,rfl⟩⟩)
  unfold Ground.succ Ground.pack
  rw [f.p.succ,R.less,f.p.pack]
  split
  · next h =>
    split
    · next _ =>
      rw [same]
      exact .inl (.inr ⟨_,_,rfl,rfl,.inr ⟨_,_,rfl,rfl,.inl ⟨_,rfl,rfl⟩⟩⟩)
    exact .inr ⟨.inr ⟨_,_,rfl,rfl,.inr ⟨_,_,rfl,rfl,.inl ⟨_,rfl,rfl⟩⟩⟩,
      nameLt (D:=D₀) ((D₀).support _ _ ((D₀).single _).choose_spec.1 _) _⟩
  next h =>
    rw [if_neg (fun l => h (lt_of_lt_of_le l bound))]
    exact .inl (.inr ⟨_,_,rfl,rfl,.inr ⟨_,_,rfl,rfl,.inr ⟨_,_,rfl,rfl,
      ⟨_,rfl,congrArg G.numeral (diffAdd facts R lt h)⟩⟩⟩⟩)

theorem pairBound (smaller : program pr_number R a < program pr_number R r)
    (same : (D₀).data (G.col x G.zero) = (D₀).data (G.col y G.zero)) (hx : (D₀).Whole R (G.col x G.zero) r n u)
    (hy : (D₀).Whole R (G.col y G.zero) a N v)
    (fit : ∀ i, raw R n (R.S i) ≠ R.zero → raw R N (add R l i) = raw R n (R.S i))
    (before : ∀ i, i < l → G.col z i = G.col v i)
    (copy : ∀ i, R5TRPrice.shift G R dist (G.col u (R.S i)) (G.col z (add R l i))) : ¬(D₀).Lt v z := by
  rintro ⟨i,_,lt⟩
  have hv : Legal D₀ v := fun j => by rw [hy]; exact (D₀).letterMem ..
  have le : l ≤ i := le_of_not_gt (fun t => (D₀).alphabetPaid.order.irrefl _ (hv i)
    (by rwa [before i t] at lt))
  obtain ⟨j,rfl⟩ := decompose (R:=R) facts le
  have p := copy j
  by_cases z' : raw R n (R.S j) = R.zero
  · rw [R5TRLastWord.close f hx z'] at p
    have e := ((shiftStrict (R:=R) facts D₀ (dist)).one (stop G) (.inl ⟨_,rfl,rfl⟩)).unique p
      (.inl ⟨_,rfl,rfl⟩)
    rw [e] at lt
    exact noBeforeStop _ _ lt
  obtain ⟨b,t',_⟩ := (D₀).existsWhole R (G.col y G.zero) a n
  have eq := R5TRLastWord.rawEq f hy t' (fit j z')
  have hz := (shiftStrict (R:=R) facts D₀ (dist)).mem _ _
    (by rw [hx]; exact (D₀).letterMem ..) p
  have irr := (D₀).alphabetPaid.order.irrefl _ hz
  rw [hx] at p
  rw [eq,t'] at lt
  have un := (shiftStrict (R:=R) facts D₀ (dist)).one _ ((D₀).letterMem R (G.col x G.zero) r n (R.S j))
  rcases pairPromote facts smaller same n (R.S j) with e|⟨e,g⟩
  · exact irr (by rwa [←un.unique p e] at lt)
  have mem := (D₀).letterMem R (G.col y G.zero) a n (R.S j)
  exact irr ((D₀).alphabetPaid.order.trans _ _ _ hz mem hz (by rwa [un.unique p e]) lt)
end
end R5TROldColumn
