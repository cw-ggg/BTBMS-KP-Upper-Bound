import R5TRMixedPrior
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

section
variable {N : Type} [LinearOrder N] [Zero N] {P : ℕ → N → N → Prop} (B : RawModel P)
abbrev moved (a r H : N) := raiseE B (owner B a) (sub B (program pr_number B r) (program pr_number B a)) H

def Offset (a r H i k : N) :=
  let x := raw B H i
  let y := raw B (moved B a r H) i
  len B (moved B a r H) = len B H ∧ (x = B.zero → y = B.zero) ∧
  (x = B.S B.zero → y = B.S B.zero) ∧
  (x = B.S (B.S k) → y = B.S (B.S (shift B (owner B a) (sub B (program pr_number B r) (program pr_number B a)) k)))
end

theorem offset (facts : Facts M) (a r H i k : M.N) : Offset R a r H i k := by
  have tr := transfer facts R (P:=fun B z => Offset B (B.left (B.left z))
      (B.right (B.left z)) (B.left (B.right z))
      (B.left (B.right (B.right z))) (B.right (B.right (B.right z))))
    (by unfold Offset; dsimp only; track_pr) (by
      intro z
      unfold Offset len raw moved owner sub raiseE R5TRTrack.shift
      action_std
      rw [(mapped ..).1]
      simp only [List.length_map,List.getElem?_map]
      generalize ((tapes _).1[(_ : ℕ)]?) = o
      cases o with
      | none => simp
      | some v =>
        simp only [Option.map_some,Option.getD_some]
        exact ⟨trivial,fun h => by rw [h]; rfl,fun h => by rw [h]; rfl,fun h => by rw [h]; rfl⟩)
    (R.pair (R.pair a r) (R.pair H (R.pair i k)))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

local notation "δ" => sub R (program pr_number R r) (program pr_number R a)

theorem bump (facts : Facts M) (small : program pr_number R a < program pr_number R r) (k : M.N) :
    let b := R5TRTrack.shift R (owner R a) δ k
    (k < owner R a → b = k ∧ b < owner R r) ∧
    (¬ k < owner R a → ¬ b < owner R r ∧ field R b r = field R k a) := by
  have t := transfer facts R (P:=fun B z =>
    let a := B.left z
    let r := B.left (B.right z)
    let k := B.right (B.right z)
    let b := R5TRTrack.shift B (B.S a) (sub B r a) k
    a < r → (k < B.S a → b = k ∧ b < B.S r) ∧ (¬k < B.S a → ¬b < B.S r ∧
      program Frozen.pr_diff B (B.pair b (B.S r)) = program Frozen.pr_diff B (B.pair k (B.S a))))
    (by dsimp only; track_pr) (by intro z; unfold R5TRTrack.shift sub; action_std;
                                   unfold TBMSY.BTBMS.NER.bump; split <;> omega)
    (R.pair (program pr_number R a) (R.pair (program pr_number R r) k))
  simp only [R.left_pair,R.right_pair] at t
  exact t small

include f in
theorem movedWord (facts : Facts M) (small : program pr_number R a < program pr_number R r)
    (same : D.data p = D.data q) (read : D.Whole R q a H x) : D.Whole R p r (moved R a r H) x := by
  obtain ⟨y,b,_⟩ := D.existsWhole R p r (moved R a r H)
  have eq (i) : G.col x i = G.col y i := by
    have d := offset (R:=R) facts a r H i
    rcases view R (raw R H i) with e|⟨n,e⟩
    · rw [R5TRLastWord.close f read e,R5TRLastWord.close f b ((d R.zero).2.1 e)]
    rcases view R n with rfl|⟨k,rfl⟩
    · rw [(exactRead f facts read).1 e,(exactRead f facts b).1 ((d R.zero).2.2.1 e)]
    rw [(exactRead f facts read).2 _ e,(exactRead f facts b).2 _ ((d k).2.2.2 e)]
    unfold R5TRNeighbors.label
    have g := bump facts small k
    by_cases l : k < owner R a
    · rw [if_pos l,if_pos (g.1 l).2,(g.1 l).1,same]
    rw [if_neg l,if_neg (g.2 l).1,(g.2 l).2]
  exact fun i => (eq i).trans (b i)

theorem down (facts : Facts M) (small : program pr_number R a < program pr_number R r)
    (e : raw R (moved R a r H) i = R.S (R.S k)) (lt : k < owner R r) :
    raw R H i = R.S (R.S k) ∧ k < owner R a := by
  have ne (k) : R.S k ≠ R.zero := by
    rw [R.z,R.s]; exact ((R.M.zero _).trans_lt (R.M.lt_next _)).ne'
  have d := offset (R:=R) facts a r H i
  rcases view R (raw R H i) with t|⟨n,t⟩
  · exact (ne _ (e.symm.trans ((d k).2.1 t))).elim
  rcases view R n with rfl|⟨u,rfl⟩
  · exact (ne _ (R.succ_injective (e.symm.trans ((d k).2.2.1 t)))).elim
  have eq := R.succ_injective (R.succ_injective (((d u).2.2.2 t).symm.trans e))
  have g := bump facts small u
  have l := of_not_not (fun h => (g.2 h).1 (eq.trans_lt lt))
  rw [←eq,(g.1 l).1]
  exact ⟨t,l⟩

include f in
theorem beforeRead (facts : Facts M) (h : D.Whole R p a H x) (g : D.Whole R p a J y)
    (ord : OldOrder D R p a H J) (w : Before R H J) : D.Lt x y := by
  obtain ⟨i,pre,l⟩ := discrepancy facts w
  refine ⟨i,?_,rawStrict f facts h g ord l⟩
  intro j hj
  rw [R.less] at hj
  exact R5TRLastWord.rawEq f h g (pre j hj)
end
end R5TRMixed
