import R5TROldColumnLocate
import R5TROldColumnAlias
import R5TRMixedClosed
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

open R5TRBooks (graphAt)
open R5TRPropagate (event Register)
open R5TRJoined (Actual)
open R5TRPrice (cost costAt)
variable {U L : M.N} {A : M.R}

abbrev old (T : Start f facts) := firstPool T.W T.F f T.cmp T.H

/-- Physical old endpoints. The upper endpoint shares the initial segment
of the supplying log through the earlier link. -/
def Prior (T : Start f facts) (q γ u y : M.R) := ∃ s L U A i x r J E B C V,
  let a := R.M.atIndex U L
  let b := R5TRClosedKeys.child R (f.p.stateAt s) a i
  Log f s L U A ∧ Occurs T q x (data G L U A) s a i ∧ r < L ∧ G.col A r = γ ∧
  f.At s b (R.S R.zero) (owner R (R.M.atIndex U r)) J ∧ Step f s (R.M.atIndex U r) b ∧
  Prefix R G (R.M.S r) U C A V ∧ Prefix R G r U E A B ∧
  R.M.atIndex E (R.M.S r) = b ∧ G.col B r = γ ∧
  G.col u G.zero = mother G s b (data G (R.M.S r) E B) ∧
  G.col y G.zero = mother G s (R.M.atIndex U (R.M.S r)) (data G (R.M.S r) C V)

def Earlier (T : Start f facts) (q : M.R) := ∀ γ u y, Prior T q γ u y →
    (old T γ).has u → (old T γ).has y → Bad G (old T γ) → (old T γ).lt u y

/-- In the bad case the original price-minimal stream contains the
source link. Unused log padding does not affect its comparison. -/
theorem paid (d : Actual T) (v : Chosen G T.P ρ.mothers q) (test : Earlier T q)
    (h : Prior T q γ u y) (hx : (old T γ).has u) (hy : (old T γ).has y)
    (cheap : cost f u < cost f y) : GoodAt G (old T γ) u := by
  apply paidBy (poolDefined T.w _ _ _) (poolTrans facts T.tails _ _) (R5TRPrice.paid f T.W T.F T.w)
    (fun _ h => h.1.1) (fun _ _ _ _ t => .inl t) hx cheap
  intro w ch
  have cmp := test _ _ _ h hx hy ⟨w,ch.1⟩
  obtain ⟨s,L,U,A,i,x,r,_,_,_,C,V,_,⟨z,eq,_⟩,l,rfl,_,_,pref,_,_,_,_,ey⟩ := h
  obtain ⟨_,mom,sel⟩ := T.back (ρ.family v) (R5TRPropagate.here G G.zero false) (G.pack z G.zero)
  rw [Register.mom,R5TRAssembly.Request.motherAt,Ground.pack,G.ar.raw.left_pair,eq] at mom
  have table := T.chart
  rw [d.price] at table
  obtain ⟨t,D',B',p,e⟩ := R5TROldColumn.coordinate facts T.writes table sel mom l ch
  refine ⟨t,⟨_,_,_,_,ey,e⟩,?_⟩
  have same : R5TROldColumn.SameLog R G y (G.col w t) := by
    refine ⟨s,R.M.S r,C,V,D',B',by rw [pref.1 _ le_rfl]; exact ey,by rw [p.1 _ le_rfl]; exact e,?_,?_⟩
    · intro n b; rw [p.1 _ b,pref.1 _ b]
    intro n b; rw [p.2 _ b,pref.2 _ b]
  have hz := ch.1.1 t
  unfold old at hx hy hz cmp
  unfold Start.cmp at hx hy cmp
  rw [d.tail] at hx hy hz cmp ⊢
  exact same.transport facts T.writes hx hy hz cmp

/-- The adjacent fourth symbol identifies closure or the old signature.
The two strict cost witnesses here use the original aliases. -/
theorem prior (v : Chosen G T.P ρ.mothers q) (τ : M.R) (hit : Occurs T q x p s a i)
    (past : ¬Current G (price G x)) :
    (G.col x (three R) = stop G ∧ Closed f s B₀) ∨ ∃ γ u y, G.col x (three R) = oldSymbol G γ ∧
      Alias T q τ x u ∧ Prior T q γ u y ∧ (old T γ).has u ∧ (old T γ).has y ∧ cost f u < cost f y := by
  obtain ⟨z,eq,l,key⟩ := id hit
  obtain ⟨⟨tag,mem,write⟩,_,src⟩ := fromMother (v.1.1 _) eq
  obtain ⟨_,L,U,A,log,g⟩ := chartRegistered T.writes mem write
  obtain ⟨rfl,rfl,rfl⟩ := motherInj g
  obtain ⟨col,head',entry,res,_⟩ := rootAt (f:=f) facts s _ l
  have start := (laws R facts _ _ _ (R.S i)).1 l
  have pos := start.2.2 (by rw [R.s]; exact R.M.lt_next _)
  have h := frontAt R facts _ _ _ _ pos (not_lt.mpr (bounds facts l).2) start.2.1
  by_cases cut : program pr_cut R (body R (R.M.atIndex U L) (trunk R (f.p.stateAt s) (R.M.atIndex U L)) i) = R.zero
  · have empty := of_not_not fun h' => past ((isCurrent f x).mpr (.inl (rawOne f facts key (h.1 h'))))
    exact .inl ⟨rawZero f facts key ((h.2 empty).2.1 cut),_,col,cut⟩
  have nonend : G.col x (three R) ≠ stop G := by
    have empty := of_not_not fun h' => past ((isCurrent f x).mpr (.inl (rawOne f facts key (h.1 h'))))
    rw [pigmentAt f facts (key _) ((h.2 empty).2.2 cut)]
    exact fun u => apart G _ _ u.symm
  obtain ⟨r,J,lt,raw',slot,step⟩ := rootResponse facts T.writes mem write src rfl l key past nonend
  obtain ⟨u,y,E,B,C,V,pref,pre,last',sig,ex,ey,pool,less,_⟩ :=
    poolPair facts T.writes T.w mem write lt step entry res
  obtain ⟨mx,my⟩ := pool T.cmp T.H
  obtain ⟨_,_,hm,w⟩ := (domainAt ..).mp mx.1.1
  have reg := chartRegistered T.writes hm w
  exact .inr ⟨_,u,y,raw',⟨_,_,_,_,_,hit,ex,.inr (fun k β h =>
    inherited log lt pre sig ex _ _ ((R5TRSibling.oldAt reg).mp h))⟩,
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,log,hit,lt,rfl,slot,step,pref,pre,last',sig,ex,ey⟩,mx,my,less⟩
end
end R5TRMixed
