import R5TRRestoreLower
import R5TRMixedLinks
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

open R5TRRestore (index Paired cropped bareAt Match leading)
open R5TRLastWord (cutRoot)

theorem crop (facts : Facts M) (h : i < count R a H) (t : M.N) :
    raw R (piece R a H i) (index R (top R (body R a H i) = R.zero) t) =
      raw R (cropped R a H i) (R.S t) := by
  have d := head R facts ((laws R facts _ _ _ i).1 h).2.1
  let c := body R a H i
  let B := part R H (R.S (root R a H i)) (root R a H (R.S i))
  rw [R5TRRestore.wholeRoot facts h]
  change raw R (cutRoot R c R.zero B) (index R (top R c = R.zero) t) =
    raw R (cutRoot R c (program pr_skip R c) B) (R.S t)
  unfold index
  split
  · rename_i e
    rw [d.2.2.1 e]
    exact ((R5TRLastWord.frontAt R facts c R.zero B _ _ t d.1).2.1 e).2
  rename_i e; rw [(d.2.1 e).1]

include f in
theorem highOffset (facts : Facts M) (e : ¬k < owner R (physicalAddr R a l)) :
    ¬k < owner R a ∧ shiftBy G R l (field R k a) =
      embed G (G.numeral (G.succ (field R k (physicalAddr R a l)))) := by
  have h := transfer facts R (P:=fun B z =>
    let a := B.left (B.left z)
    let l := B.left (B.right z)
    let k := B.right (B.right z)
    let b := B.pair (B.left a) (add B (B.S (B.right a)) l)
    let m := program Frozen.pr_diff B (B.pair k (owner B a))
    ¬k < owner B b → ¬k < owner B a ∧ l < m ∧ sub B m l =
      B.S (program Frozen.pr_diff B (B.pair k (owner B b)))) (by dsimp only; track_pr) (by
      intro z
      unfold owner sub add
      action_std
      rw [unpair (α:=Route) (β:=ℕ)]
      simp only [ofNat_nat,number,R5TRTrack.address,BTBMS.ColAddr.num,U]; omega) (R.pair (R.pair a a) (R.pair l k))
  simp only [R.left_pair,R.right_pair] at h
  obtain ⟨u,v,w⟩ := h e
  refine ⟨u,?_⟩
  unfold shiftBy Ground.pack Ground.succ
  rw [R.less,if_pos v,f.p.pack,f.p.succ]
  exact congrArg (fun n => embed G (G.numeral n)) w

def Copies (f : Frame path R) (α p y : M.R) := Fork f α p y ∨ ∀ k β, AtName f y k β → Ref f p k β

def RecordedAt (f : Frame path R) (y : M.R) := ∃ s L U A,
  y = mother G s (R.M.atIndex U L) (data G L U A) ∧ R5TRSibling.Chain f s L U

theorem classifyName (prev : ∃ β, Past T.W T.F (mother G s a p) β ∧ (axis T.W).lt β (stamp G γ))
    (cp : Copies f γ (mother G s a p) y) (atn : AtName f y k x) :
    Match T.D (stamp G γ) (tint T.D R (mother G s a p) a i k) (leading G (G.col ((D₀).data y) k)) := by
  obtain ⟨β,h,l⟩ := prev
  have src : Ref f (mother G s a p) k x ∨ k = owner R a ∧ x = stamp G γ := by
    rcases cp with fork|g
    · have reg := chartRegistered T.writes h.1 h.2
      rcases (R5TRSibling.inherited reg fork).mp atn with b|⟨_,_,_,e,h⟩
      · exact .inl b
      obtain ⟨rfl,rfl,_⟩ := motherInj e
      exact .inr h
    exact .inl (g _ _ atn)
  unfold tint
  rcases src with ref|⟨rfl,rfl⟩
  · obtain ⟨m,t⟩ := R5TRSibling.before T h l ref
    rw [if_pos (R5TRRestore.oldLow facts ref),R5TRSibling.readName facts atn m]
    have eq : G.col (T.D.data (mother G s a p)) k = x :=
      R5TRLastWord.query facts T.writes ⟨β,h⟩ ref
    rw [eq]; exact .old x m t
  rw [if_neg (lt_irrefl _),R5TRRestore.zeroOffset (f:=f) facts,
    R5TRSibling.readName facts atn (stamped T.W _)]
  exact .host

theorem aligned {c : M.N} (src : program pr_column R (R.pair (f.p.stateAt s) a) = R.S c)
    (prev : ∃ β, Past T.W T.F (mother G s a p) β ∧ (axis T.W).lt β (stamp G γ))
    (cp : Copies f γ (mother G s a p) u) (rec : RecordedAt f u)
    (eq : u = mother G s B₀ e) (h : i < count R a H₀)
    (key : Key T.D R (mother G s a p) a H₀ (root R a H₀ i) (root R a H₀ (R.S i)) x)
    (word : (D₀).Whole R u B₀ (cropped R a H₀ i) y) : R5TRRestore.Aligned R T.D (stamp G γ) x y := by
  have start := (laws R facts _ _ _ (R.S i)).1 h
  have pos := start.2.2 (by rw [R.s]; exact R.M.lt_next _)
  have g := R5TRSplit.frontAt R facts _ _ _ _ pos (not_lt.mpr (bounds facts h).2) start.2.1
  have test : bareAt R G x = (top R (body R a H₀ i) = R.zero) := by
    refine propext ⟨fun hx => ?_,fun z => rawZero f facts key (g.2 z).1⟩
    by_contra ne
    exact apart G _ _ ((show G.col x (two R) = stop G from hx).symm.trans (rawOne f facts key (g.1 ne)))
  refine ⟨R5TRLastWord.start f word (R5TRLastWord.measure R facts _ _ _ R.zero).2.2.1,?_⟩
  rw [test]
  intro t
  have same := crop facts h t
  rcases view R (raw R (cropped R a H₀ i) (R.S t)) with z|⟨m,g⟩
  · rw [rawZero f facts key (same.trans z),R5TRLastWord.close f word z]
    exact .nil
  rcases view R m with rfl|⟨n,rfl⟩
  · rw [rawOne f facts key (same.trans g),R5TRLastWord.start f word g]
    exact .more .nil
  rw [pigmentAt f facts (key _) (same.trans g)]
  by_cases l : n < owner R B₀
  · rw [R5TRLastWord.earlier f facts word g l]
    obtain ⟨_,L,U,B,e',log⟩ := rec
    obtain ⟨rfl,addr,rfl⟩ := motherInj (eq.symm.trans e')
    have col := (rootAt (f:=f) facts s a h).1
    have rest := (R5TRClosed.shape facts (f.p.valid s) a c i src).2 h
    change trunk R (f.p.stateAt s) B₀ = _ at rest
    rw [addr] at col rest l
    obtain ⟨o,b,eq',_⟩ := oldIndex facts log col (.inr (by rw [rest])) g l
    exact .more (.more (classifyName prev cp ⟨s,L,U,B,o,e',log,b,eq',rfl⟩))
  rw [(exactRead f facts word).2 _ g]
  obtain ⟨low,v⟩ := highOffset (f:=f) facts l
  unfold tint R5TRNeighbors.label
  rw [if_neg l,if_neg low,v]
  exact .more (.more (.high _))
end
end R5TRMixed
