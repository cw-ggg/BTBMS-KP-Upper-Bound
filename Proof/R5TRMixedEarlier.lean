import R5TRMixedSender
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 3600
namespace R5TRMixed.Sender
open R5TRRegistration (Before)
open R5TRLastWord (cutRoot trunk)
open R5TRSplit (owner)
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRNest R5TRAlignment
open R5UpperKernel (weak_test)
open R5TRPropagate (limit)
open R4Validity (enc)
open TBMS.Native (Expr)
noncomputable section
section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

abbrev cut (x a c : N) := cutRoot R c (program pr_skip R c) (trunk R x a)

def Check (x t c C m q H a r : N) :=
  program pr_column R (R.pair x t) = R.S c → program pr_column R (R.pair x a) = R.S C →
  R.zero < limit R c → cell R x t R.zero (R.S (program pr_number R m)) R.zero →
  cell R x t (R.S R.zero) (R.S q) H → q < program pr_number R a →
  sees R t m → runs R x (R.S R.zero) m r = R.S a →
    Before R (cut R x t c) (moved R a t (cut R x a C))
end

theorem checkStd {E : BTBMS.Forest} (h : BTBMS.IsStd E) (t c C m q H a r : ℕ) :
    Check U (encode (enc E)) t c C m q H a r := by
  rw [←encode_ofNat (α:=Addr) t,←encode_ofNat (α:=Addr) a]
  unfold Check cell sees runs limit cut cutRoot moved owner raiseE sub Before
  rw [R5TRClosed.trunkStd,R5TRClosed.trunkStd]
  simp only [program_std,pair_std,prod_std,zero_std,succ_std,ofNat_encode,ofNat_nat,encode_nat,
    expr_zero,some_iff,num_std,encode_injective.eq_iff]
  intro src dst lt old new low start w
  exact physical h src dst lt old new low start w

variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}

theorem model (facts : Facts M) {x t c C m q H a : M.N} (v : Valid R x)
    (col : program pr_column R (R.pair x t) = R.S c)
    (dst : program pr_column R (R.pair x a) = R.S C) (lt : R.zero < limit R c)
    (old : cell R x t R.zero (R.S (program pr_number R m)) R.zero)
    (new : cell R x t (R.S R.zero) (R.S q) H) (low : q < program pr_number R a)
    (seen : sees R t m) (path : Arrives R x (R.S R.zero) m a) :
    Before R (cut R x t c) (moved R a t (cut R x a C)) := by
  obtain ⟨b,u,rfl⟩ := v
  obtain ⟨r,w⟩ := path
  let h := Raw.PR.id.left.left.left.left
  let law := (h.rel h weak_test.1).imp (show Raw.PRPred (fun B z =>
    let f := B.left (B.left (B.left z))
    let g := B.right (B.left (B.left z))
    let l := B.right (B.left z)
    Check B (program state_pr B (B.left f)) (B.right f) (B.left (B.left g)) (B.right (B.left g))
      (B.left (B.right g)) (B.right (B.right g)) (B.left (B.left l)) (B.right (B.left l))
      (B.right l)) from by
      dsimp only
      unfold Check cell limit sees runs Before
      track_pr)
  have test := transfer facts R law (by
    intro y
    simp only [weak_test.exact]
    rintro ⟨E,_,he,_,_⟩
    rw [program_std,ofNat_nat,encode_nat,readState he]
    exact checkStd ((R4Forest.Histories.represented _).mpr ⟨_,he⟩) _ _ _ _ _ _ _ _)
    (R.pair (R.pair (R.pair (R.pair b t) (R.pair (R.pair c C) (R.pair m q))) (R.pair (R.pair H a) r)) R.zero)
  simp only [R.left_pair,R.right_pair] at test
  exact test u col dst lt old new low seen w
end
end R5TRMixed.Sender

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

/-- Every original old-signature comparison follows from the physical
one-key walk. This works for the actual sibling outside the host heights. -/
theorem priorStrict (d : Actual T) (pair : Prior T q γ x y)
    (dx : (old T γ).has x) (dy : (old T γ).has y) : (old T γ).lt x y := by
  obtain ⟨s,L,U,A,i,_,r,J,E,B,D,V,log,⟨_,_,lt,_⟩,l,_,slot,st,_,_,_,_,ex,ey⟩ := id pair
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
  obtain ⟨_,_,_,_,_,gx,sx⟩ := R5TRNest.logged T.writes dx.1.1
  obtain ⟨_,_,_,_,_,gy,sy⟩ := R5TRNest.logged T.writes dy.1.1
  obtain ⟨u,eqx,_⟩ := motherInj (gx.symm.trans ex)
  obtain ⟨v,eqy,_⟩ := motherInj (gy.symm.trans ey)
  rw [u,eqx] at sx
  rw [v,eqy] at sy
  have cmp := Sender.model facts (f.p.valid _) col sy pos old slot low seen (walkLog facts log le)
  have same := R.succ_injective (col.symm.trans sx)
  rw [same] at cmp
  refine (rawIff d pair dx dy ex ey ?_).mpr cmp
  have step := (preserve R facts R.zero _ _ _ seen).2.1
  rcases le.eq_or_lt with eq|lt
  · rw [eq]; exact step
  exact ((log.record facts).increasing facts _ _ lt le_rfl).trans step

theorem earlier (d : Actual T) (q : M.R) : Earlier T q :=
  fun _ _ _ pair dx dy _ => priorStrict d pair dx dy

theorem rawEarlier (d : Actual T) (q : M.R) : RawEarlier T q :=
  (earlier_iff d).mp (earlier d q)
end
end R5TRMixed
