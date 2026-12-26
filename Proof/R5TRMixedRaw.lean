import R5TROldColumnRoute
import R5TRMixedOffset
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRMixed
open R5TRNeighbors
open R5TRLastWord (trunk)
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open R5TRSplit
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window)
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) {D : Frozen G}
  {W : Window G} {F : M.F} {p q x y : M.R} {n : ℕ} {i a H b J j l r k s t d z : M.N}

open R5TRAssembly (Start Span)
open R5TRAssembly.Request (allSlots)
open R5TRClosed (physicalAddr record)
open R5TRClosedKeys (trunkLow countLow childLow)
open R5TRTerminal (Read Body Children selected good)
open R5TRPropagate (limit)
open R5TRSibling (Fork AtName dictionary)
open R5TRBooks (col domainAt)
variable {f} {facts : Facts M} {T : Start f facts} {ρ : Span T}
  {u v w e τ γ : M.R} {X : Type} {Γ : Ctx M X}
local notation "Q" => allSlots G q
local notation "σ" => G.pair Q τ
local notation "H₀" => trunk R (f.p.stateAt s) a
local notation "B₀" => physicalAddr R a (root R a H₀ i)
local notation "D₀" => dictionary T.W f facts
local notation "mixed" => Pools.row (R5TRSibling.pool T) q

open R5TRLastWord (block)
open R5TRJoined (Actual)
open R5TRBooks (domain)
open R5TRPropagate (event)
open R5TRPhysicalCover (Above modelCover)
open R5TROldColumn (actualLog walkLog)
open R5TRPropagate (emptyIff)
open R5TRRegistration (Before)

abbrev first (f : Frame path R) (s a : M.N) (x : M.R) :=
  block f s a (col f x) (program pr_skip R (col f x))
local notation "X₀" => first f s r x
local notation "Y₀" => first f s a y
local notation "Z₀" => moved R a r Y₀
local notation "D₁" => frozen T.W f facts

theorem above (pair : Prior T q γ x y) :
    ∃ s t a e g n Y, G.col x G.zero = mother G s t e ∧ G.col y G.zero = mother G s a g ∧
      program pr_number R a < program pr_number R t ∧
      Above R (f.p.stateAt s) t (R.S R.zero) a n Y := by
  obtain ⟨s,L,U,A,i,_,r,J,E,B,D,V,log,⟨_,_,lt,_⟩,l,_,slot,st,_,_,_,_,ex,ey⟩ := pair
  let H := trunk R (f.p.stateAt s) (R.M.atIndex U L)
  obtain ⟨col,h,old,seen,_⟩ := rootAt (f:=f) facts s _ lt
  obtain ⟨_,_,c,cut,_⟩ := st
  obtain rfl := R.succ_injective (c.symm.trans col)
  have diff := (log.record facts).increasing facts _ _ l le_rfl
  have empty : top R (R5TRSplit.body R (R.M.atIndex U L) H i) = R.zero := by
    by_contra neq
    rw [(firstLaw R facts _).2.2.2,(h.2.1 neq).1,show program pr_rAt R _ = _ from h.1] at cut
    have same := congrArg R.left (R.succ_injective cut)
    rw [R.left_pair,R.left_pair] at same
    exact diff.ne (R.succ_injective same.symm)
  rw [empty] at old
  have pos : R.zero < limit R (R5TRSplit.body R (R.M.atIndex U L) H i) := by
    refine lt_of_le_of_ne (by rw [R.z]; exact R.M.zero _) ?_
    exact fun t => (emptyIff R facts _ _ _ _ h.1).2 t empty
  have le := (R.M.next _ _).mpr l
  have low := (log.record facts).increasing facts _ _ (R.M.lt_next r) le
  obtain ⟨n,Y,above⟩ := modelCover facts (f.p.valid _) col pos old slot low seen (walkLog facts log le)
  refine ⟨_,_,_,_,_,n,Y,ex,ey,?_,above⟩
  have step := (preserve R facts R.zero _ _ _ seen).2.1
  rcases le.eq_or_lt with eq|lt
  · rw [eq]; exact step
  exact ((log.record facts).increasing facts _ _ lt le_rfl).trans step

theorem sameLookup (pair : Prior T q γ x y)
    (dx : M.upper x (R5TRBooks.domain T.W T.F f)) :
    (D₁).data (G.col x G.zero) = (D₁).data (G.col y G.zero) := by
  obtain ⟨s,L,U,A,i,_,r,J,E,B,D,V,log,_,l,rfl,_,_,p,h,last',sig,ex,ey⟩ := pair
  rw [←last'] at ex
  have lx := (actualLog T.writes dx ex).1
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
  have use (b) : All T.W f b ((D₁).data b) :=
    ((binary_family G (allLow T.W f)).choose_spec b _).mp ((D₁).single b).choose_spec.1
  apply (allSingle T.W f facts _).unique (use (G.col x G.zero))
  unfold All R5TRFibres.Query
  simp only [refs]
  exact use _



/-- The raw indices that can be read on either side refer to the same
strictly increasing prefix of physical parent numbers. -/
theorem twoOrders (pair : Prior T q γ x y)
    (dx : M.upper x (R5TRBooks.domain T.W T.F f)) (dy : M.upper y (R5TRBooks.domain T.W T.F f))
    (ex : G.col x G.zero = mother G s r u) (ey : G.col y G.zero = mother G s a v)
    (small : program pr_number R a < program pr_number R r) :
    OldOrder D₁ R (G.col x G.zero) r X₀ Z₀ ∧ OldOrder D₁ R (G.col x G.zero) r Z₀ X₀ := by
  obtain ⟨s',L,U,A,i,w,k,J,E,B,C,V,log,_,l,rfl,_,_,p,h,last',_,xx,yy⟩ := pair
  rw [←last'] at xx
  rw [←p.1 _ le_rfl] at yy
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (ex.symm.trans xx)
  obtain ⟨_,rfl,rfl⟩ := motherInj (ey.symm.trans yy)
  obtain ⟨_,tag,ht,write⟩ := (domainAt ..).mp dx
  obtain ⟨_,_,_,_,_,gx,sx⟩ := R5TRNest.logged T.writes dx
  obtain ⟨s₀,_,_,_,_,gy,sy⟩ := R5TRNest.logged T.writes dy
  obtain ⟨rfl,eqx,_⟩ := motherInj (gx.symm.trans xx)
  obtain ⟨rfl,eqy,_⟩ := motherInj (gy.symm.trans yy)
  rw [eqx] at sx
  rw [eqy] at sy
  rw [xx] at write ⊢
  have lx := (actualLog T.writes dx xx).1
  have ly := log.prefix ((R.M.next _ _).mpr l) p
  have oldX (j n) (read : raw R (first f s₀ (R.M.atIndex E (R.M.S k)) x) j = R.S (R.S n))
      (low : n < owner R (R.M.atIndex E (R.M.S k))) :
      ∃ m, m < R.M.S k ∧ n = owner R (R.M.atIndex E m) := by
    obtain ⟨m,l,e,_⟩ := oldIndex facts (R5TRSibling.chain lx) sx (.inr rfl) read low
    exact ⟨m,l,e⟩
  let a := R.M.atIndex C (R.M.S k)
  let r := R.M.atIndex E (R.M.S k)
  have oldY (j n) (read : raw R (moved R a r (first f s₀ a y)) j = R.S (R.S n))
      (low : n < owner R r) : ∃ m, m < R.M.S k ∧ n = owner R (R.M.atIndex E m) := by
    obtain ⟨raw',lt⟩ := down facts small read low
    obtain ⟨m,l,e,_⟩ := oldIndex facts (R5TRSibling.chain ly) sy (.inr rfl) raw' lt
    refine ⟨m,l,?_⟩
    rw [h.1 m (R.M.lt_next_iff.mp l),e,p.1 m l.le]
  have ordered (i j : M.N) (lt : i < j) (left : ∃ m, m < R.M.S k ∧ i = owner R (R.M.atIndex E m))
      (right : ∃ m, m < R.M.S k ∧ j = owner R (R.M.atIndex E m)) :
      (D₁).names.lt (G.col ((D₁).data (G.col x G.zero)) i) (G.col ((D₁).data (G.col x G.zero)) j) := by
    obtain ⟨m,l,rfl⟩ := left
    obtain ⟨n,h,rfl⟩ := right
    rw [xx,atName facts T.writes ht write lx l,atName facts T.writes ht write lx h]
    apply (R5TRBooks.sorted T.writes tag ht _ _ _ _ write n h).2.2 m
    rw [owner,owner,R.s] at lt
    have less := (R.M.next _ _).mp (R.M.lt_next_iff.mp lt)
    rcases lt_trichotomy m n with w|rfl|w
    · exact w
    · exact (lt_irrefl _ less).elim
    exact (less.not_ge ((lx.record facts).increasing facts _ _ w l.le).le).elim
  rw [xx] at ordered
  exact ⟨fun j u v l h t b => ordered u v t (oldX j u l (t.trans b)) (oldY j v h b),
    fun j u v l h t b => ordered u v t (oldY j u l (t.trans b)) (oldX j v h b)⟩

theorem rawIff (d : Actual T) (pair : Prior T q γ x y)
    (dx : (old T γ).has x) (dy : (old T γ).has y)
    (ex : G.col x G.zero = mother G s r u) (ey : G.col y G.zero = mother G s a v)
    (small : program pr_number R a < program pr_number R r) :
    (old T γ).lt x y ↔ Before R X₀ Z₀ := by
  have dom := dx.1.1
  have dom' := dy.1.1
  obtain ⟨m,h⟩ := R5TRLastWord.readExists D₁ dom (program pr_skip R (col f x))
  obtain ⟨n,g⟩ := R5TRLastWord.readExists D₁ dom' (program pr_skip R (col f y))
  obtain ⟨l,r'⟩ := twoOrders pair dom dom' ex ey small
  have b := R5TRPhysicalCover.whole facts dom ex h
  have c := R5TRPhysicalCover.whole facts dom' ey g
  have m' := movedWord (f:=f) facts small (sameLookup pair dom) c
  unfold old Start.cmp
  rw [d.tail]
  refine (R5TRLastWord.onDomain facts T.writes dom dom' (event G G.zero false)).trans ?_
  rw [←R5TRClosed.cursor (f:=f) (facts:=facts)] at h g
  rw [R5TRLastWord.onReads facts h g]
  refine ⟨?_,beforeRead (f:=f) facts b m' l⟩
  intro lt
  by_contra no
  rcases ((R5TRRegistration.laws R facts _ _ R.zero).2.2.resolve_left no) with eq|gt
  · obtain ⟨i,w⟩ := lt
    exact different b w (R5TRLastWord.rawEq f b m' (congrArg (fun e => raw R e i) eq))
  obtain ⟨i,w⟩ := lt
  obtain ⟨j,w'⟩ := beforeRead (f:=f) facts m' b r' gt
  rcases le_total i j with t|t
  · exact impossible m' b w' t w.2
  exact impossible b m' w t w'.2

/-- No frozen letters, selected aliases or costs occur in the conclusion. -/
def RawEarlier (T : Start f facts) (q : M.R) := ∀ γ x y, Prior T q γ x y →
    (old T γ).has x → (old T γ).has y → Bad G (old T γ) →
    ∀ s r a u v, G.col x G.zero = mother G s r u → G.col y G.zero = mother G s a v →
      program pr_number R a < program pr_number R r →
      ∀ n Y, Above R (f.p.stateAt s) r (R.S R.zero) a n Y →
        Before R (first f s r x) (moved R a r (first f s a y))

theorem earlier_iff (d : Actual T) : Earlier T q ↔ RawEarlier T q := by
  constructor
  · intro h γ x y p hx hy bad s r a u v ex ey small _ _ _
    exact (rawIff d p hx hy ex ey small).mp (h γ x y p hx hy bad)
  intro h γ x y p hx hy bad
  obtain ⟨s,r,a,u,v,n,Y,ex,ey,small,cap⟩ := above p
  exact (rawIff d p hx hy ex ey small).mpr (h γ x y p hx hy bad s r a u v ex ey small n Y cap)
end
end R5TRMixed
