import R5TRMixedAlign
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

open R5TRLastWord (Reads)
open R5TRSibling (firstKey)
open R5TRBooks (graphAt)

def Alias (T : Start f facts) (q τ x y : M.R) := ∃ s a i p e,
  Occurs T q x p s a i ∧ G.col y G.zero = mother G s (R5TRClosedKeys.child R (f.p.stateAt s) a i) e ∧
    Copies f (G.pair (allSlots G q) τ) (mother G s a p) (G.col y G.zero)

theorem copiesLow (f : Frame path R) (γ : M.R) : Binary (M:=M) (Copies f γ) := by
  intro _ _ _ _ p y
  refine (R5TRSibling.forkLow f (Real.const _) (real p) (real y)).or (allN ?_)
  intro _ _ _ r _ h
  refine allR ?_
  intro _ _ _ t _ z
  have l := r.trans t
  exact (R5TRSibling.atLow f (real (l.real y)) (num (t.num h)) (real z)).imp
    (refLow f (real (l.real p)) (num (t.num h)) (real z))

theorem aliasLow (T : Start f facts) (q τ : M.R) : Binary (M:=M) (Alias T q τ) := by
  intro _ _ _ _ x y
  refine exN ?_
  intro _ _ _ u _ s
  refine exN ?_
  intro _ _ _ v _ a
  refine exN ?_
  intro _ _ _ h _ i
  refine exR ?_
  intro _ _ _ l _ p
  refine exR ?_
  intro _ _ _ r _ e
  have m := u.trans (v.trans (h.trans (l.trans r)))
  have S := num ((v.trans (h.trans (l.trans r))).num s)
  have A := num ((h.trans (l.trans r)).num a)
  have I := num ((l.trans r).num i)
  have Y := G.col_def (real (m.real y)) (Local.Num.const G.zero)
  have P := real (r.real p)
  exact (occursLow T q S A I (real (m.real x)) P).and
    ((Y.eq (motherLow G S (childLow f S A I) (real e))).and
      ((motherLow G S A P).binary Y (copiesLow f (G.pair (allSlots G q) τ))))

theorem prev (tok : G.edge (tokens T.W T.F) Q τ) (eq : G.col (G.col q z) G.zero = mother G s a p) :
    ∃ β, Past T.W T.F (mother G s a p) β ∧ (axis T.W).lt β (stamp G σ) := by
  obtain ⟨β,⟨hb,w⟩,lt⟩ := ((tokenAt _ _ _ _).mp tok).1 (G.pack z G.zero)
  rw [R5TRAssembly.Request.motherAt,Ground.pack,G.ar.raw.left_pair,eq] at w
  exact ⟨β,⟨hb,w⟩,lt⟩

theorem restore (v : Chosen G T.P ρ.mothers q) (tok : G.edge (tokens T.W T.F) Q τ)
    (h : Alias T q τ x y) (st : Static f y) (rec : RecordedAt f (G.col y G.zero))
    (read : Reads f (D₀) (firstKey f y) w) : R5TRRestore.Aligned R T.D (stamp G σ) x w := by
  obtain ⟨s,a,i,p,d,⟨z,eq,l,key⟩,e,cp⟩ := h
  obtain ⟨_,_,src⟩ := fromMother (v.1.1 _) eq
  refine aligned src (prev tok eq) cp rec e l key ?_
  obtain ⟨_,_,_,g,actual⟩ := R5TRBooks.source f st
  have E := e
  rw [g,aliasMother] at E
  obtain ⟨rfl,rfl,rfl⟩ := motherInj E
  have ec := R.succ_injective (actual.symm.trans (rootAt (f:=f) facts _ a l).1)
  have b := (R5TRLastWord.onSource g actual).mp read
  have rest := (R5TRClosed.shape facts (f.p.valid _) a _ i src).2 l
  rw [R5TRLastWord.block,R5TRClosedKeys.child,rest,ec] at b
  rw [e]; exact b

theorem within (facts : Facts M) {H a r : M.N} (lt : i < width R (part R H (R.S a) r)) :
    a < add R (R.S a) i ∧ add R (R.S a) i < r := by
  have h := transfer facts R (P:=fun B z =>
    let H := B.left (B.left z)
    let a := B.right (B.left z)
    let r := B.left (B.right z)
    let i := B.right (B.right z)
    i < width B (part B H (B.S a) r) → a < add B (B.S a) i ∧ add B (B.S a) i < r)
    (by dsimp only; track_pr) (by
      intro z; unfold width part add; action_std
      rw [portion,TBMSY.Band.list_columns,List.length_drop,List.length_take]; omega)
    (R.pair (R.pair H a) (R.pair r i))
  simp only [R.left_pair,R.right_pair] at h
  exact h lt

theorem issue (tok : G.edge (tokens T.W T.F) Q τ) (hit : Occurs T q x p s a i)
    (cur : Current G (price G x)) : ∃ y, (mixed).has y ∧ Alias T q τ x y ∧
      ¬((R5TRAssembly.Request.pool T).row q).has y := by
  obtain ⟨z,eq,l,key⟩ := id hit
  have lk := (currentIff f facts rfl l key).mp cur
  obtain ⟨lt,hi⟩ := within facts ((laws R facts _ _ _ i).1 l).1
  have extra : R5TRLater.Proposal.Extra f s a B₀ p σ := by
    refine ⟨q,τ,z,rfl,eq,?_⟩
    simp only [physicalAddr,R.right_pair,R.left_pair]
    exact ⟨trivial,lt,hi,lk⟩
  obtain ⟨d,ext,fork⟩ := R5TRSibling.issue T tok eq extra lk
  let y := name G s B₀ (limit R (body R a H₀ i)) d
  have e : G.col y G.zero = mother G s B₀ d := aliasMother ..
  have mem : (mixed).has y := (R5TRSibling.member tok).mpr (.inr
    ⟨⟨_,_,_,_,rfl,(rootAt (f:=f) facts s a l).1⟩,by rw [e]; exact ext⟩)
  exact ⟨y,mem,⟨s,a,i,p,d,hit,e,.inl (by rw [e]; exact fork)⟩,
    fun w => R5TRSibling.notRegistered facts fork (e ▸ (R5TRSibling.oldIff tok mem).mp w)⟩

omit [LinearOrder M.N] [Zero M.N] in
theorem partsLow (G : Ground M) : Binary (M:=M) (fun z x => price G x = z) :=
  fun z x => (initialLow (real x) G.zero 4).eq (real z)

abbrev parts (G : Ground M) := R5TRBooks.graph G (E:=fun z x => price G x = z) (partsLow G)
abbrev group (T : Start f facts) (q b : M.R) := R5TRClock.filter (keys T q).alphabet (G.edge (parts G) b)

variable {b₀ : M.R}
theorem same (l : (group T q b₀).has x) : price G x = b₀ := (graphAt G (E:=fun z x => price G x = z) (partsLow G) _ _).mp l.2

theorem onMixed (v : Chosen G T.P ρ.mothers q) (tok : G.edge (tokens T.W T.F) Q τ)
    (h : Alias T q τ x y) (k : (mixed).has y) :
    ∃ w, Reads f (D₀) (firstKey f y) w ∧ R5TRRestore.Aligned R T.D (stamp G σ) x w := by
  obtain ⟨w,r,_⟩ := R5TRSibling.uniqueRead k (program pr_skip R (col f y))
  obtain ⟨_,_,_,_,e,c,_⟩ := R5TRSibling.receipt tok k
  exact ⟨_,r,restore v tok h (R5TRSibling.sourced k) ⟨_,_,_,_,e,c⟩ r⟩

def fresh (v : Chosen G T.P ρ.mothers q) (tok : G.edge (tokens T.W T.F) Q τ)
    (cur : Current G b₀) : Read G (group T q b₀) (mixed) where
  graph := R5TRBooks.graph G (aliasLow T q τ)
  total := by
    intro x h
    obtain ⟨_,_,_,_,e⟩ := domain.mp h.1
    obtain ⟨_,mem,r,_⟩ := issue tok e ((same h).symm ▸ cur)
    exact ⟨_,mem,(graphAt G (aliasLow T q τ) _ _).mpr r⟩
  strict := by
    rintro x y u t l r ⟨_,diff⟩ a b g h
    obtain ⟨_,read,w⟩ := onMixed v tok ((graphAt G (aliasLow T q τ) _ _).mp g) a
    obtain ⟨_,read',w'⟩ := onMixed v tok ((graphAt G (aliasLow T q τ) _ _).mp h) b
    obtain ⟨_,_,d⟩ := R5TRRestore.wins (D:=T.D) (f:=f) l.1.1 ((same l).trans (same r).symm) diff
      (stamped T.W _) w w'
    exact (R5TRSibling.comparison read read').mpr ⟨_,d⟩
end
end R5TRMixed
