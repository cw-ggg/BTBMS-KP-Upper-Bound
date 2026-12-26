import R5TRMixedRows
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


theorem rootAt (facts : Facts M) (s a : M.N) (h : i < count R a (trunk R (f.p.stateAt s) a)) :
    let H := trunk R (f.p.stateAt s) a
    let c := body R a H i
    let b := physicalAddr R a (root R a H i)
    program pr_column R (R.pair (f.p.stateAt s) b) = R.S c ∧
    Head R c (owner R a) ∧ f.At s b R.zero (owner R a) (top R c) ∧
    program pr_resolve R (R.pair b (program pr_number R a)) = R.S a ∧
    ¬owner R a < R.left (answer R c) := by
  obtain ⟨l,e,_⟩ := (laws R facts _ _ _ i).1 h
  obtain ⟨col,res⟩ := R5TRClosed.physicalRead facts _ _ _ l
  have d := head R facts e
  have bound := bounded R facts (f.p.valid s) col
  exact ⟨col,d,(slot_of_column R facts col _).trans d.1,res,fun lt => bound (lt_of_eq_of_lt e lt)⟩

variable (f)
theorem currentLink (facts : Facts M) (eq : H = trunk R (f.p.stateAt s) a) (h : i < count R a H)
    (key : Key D R p a H (root R a H i) (root R a H (R.S i)) y)
    (new : Current G (price G y)) : Link R (f.p.stateAt s) (physicalAddr R a (root R a H i)) a := by
  subst H
  let H := trunk R (f.p.stateAt s) a
  obtain ⟨col,d,_,res,le⟩ := rootAt (f:=f) facts s a h
  let c := body R a H i
  have e := (laws R facts _ _ _ (R.S i)).1 h
  have l := e.2.2 (by rw [R.s]; exact R.M.lt_next _)
  have t := frontAt R facts _ _ _ _ l (not_lt.mpr (bounds facts h).2) e.2.1
  apply (step_iff f facts _ _ _).mp
  refine ⟨c,R.right (answer R c),col,?_,res⟩
  by_cases empty : top R c = R.zero
  · have raw' := t.2 empty
    have a₂ := rawZero f facts key raw'.1
    have a₃ := ((isCurrent f y).mp new).resolve_left (fun p => apart G _ _ (a₂.symm.trans p))
    have ne : program pr_cut R c ≠ R.zero := fun eq =>
      apart G _ _ ((rawZero f facts key (raw'.2.1 eq)).symm.trans a₃)
    have equal := ((rawParent f facts key (raw'.2.2 ne)).resolve_right le).mp a₃
    have first := d.2.2.2.resolve_left (fun w => ne w.1)
    change R.left (answer R c) = R.S (program pr_number R a) at equal
    rw [first,←equal,R.pair_unpair]
  obtain ⟨_,z⟩ := d.2.1 empty
  have g := d.2.2.2.resolve_left (fun w => empty w.2.2)
  change answer R c = _ at z
  change program pr_first R (program pr_cut R c) = R.S (answer R c) at g
  rw [g,z,R.right_pair]

theorem currentIff (facts : Facts M) (eq : H = trunk R (f.p.stateAt s) a) (h : i < count R a H)
    (key : Key D R p a H (root R a H i) (root R a H (R.S i)) y) :
    Current G (price G y) ↔ Link R (f.p.stateAt s) (physicalAddr R a (root R a H i)) a := by
  refine ⟨currentLink f facts eq h key,fun link => (isCurrent f y).mpr ?_⟩
  subst H
  let H := trunk R (f.p.stateAt s) a
  obtain ⟨col,d,_,_,le⟩ := rootAt (f:=f) facts s a h
  let c := body R a H i
  have e := (laws R facts _ _ _ (R.S i)).1 h
  have l := e.2.2 (by rw [R.s]; exact R.M.lt_next _)
  have t := frontAt R facts _ _ _ _ l (not_lt.mpr (bounds facts h).2) e.2.1
  by_cases empty : top R c = R.zero
  · obtain ⟨r,B,o,g,_⟩ := (step_iff f facts _ _ _).mpr link
    have eq := R.succ_injective (Eq.trans o.symm col)
    subst r
    have ne : program pr_cut R c ≠ R.zero := by
      intro w
      have nil : program pr_first R R.zero = R.zero :=
        transfer facts R (P:=fun A _ => program pr_first A A.zero = A.zero)
          (by track_pr) (by intro _; action_std; rfl) R.zero
      change program pr_cut R (body R a H i) = _ at w
      rw [w,nil,R.z,R.s] at g
      exact (R.M.zero _).not_gt ((R.M.lt_next _).trans_eq g.symm)
    have r := d.2.2.2.resolve_left (fun w => ne w.1)
    have u := congrArg R.left (R.succ_injective (r.symm.trans g))
    rw [R.left_pair] at u
    exact .inr (((rawParent f facts key ((t.2 empty).2.2 ne)).resolve_right le).mpr u)
  exact .inl (rawOne f facts key (t.1 empty))

variable {f} {A tag : M.R} {L U : M.N}
open R5TRPropagate (event limit)
open R5TRBooks (writtenTag domainAt firstBefore)

/-- A root which is neither a single naked slot nor a fresh return has
an actual second slot. Recover the old link from its fourth symbol. -/
theorem rootResponse (facts : Facts M) (chart : Chart G (axis W) (Update f) F)
    (mem : (axis W).has tag)
    (e : G.edge F tag (mother G s (R.M.atIndex U L) (data G L U A)))
    (src : program pr_column R (R.pair (f.p.stateAt s) (R.M.atIndex U L)) = R.S k)
    (eq : H = trunk R (f.p.stateAt s) (R.M.atIndex U L))
    (lt : i < count R (R.M.atIndex U L) H)
    (key : Key (frozen W f facts) R (mother G s (R.M.atIndex U L) (data G L U A))
      (R.M.atIndex U L) H (root R (R.M.atIndex U L) H i) (root R (R.M.atIndex U L) H (R.S i)) y)
    (past : ¬ Current G (price G y)) (nonend : G.col y (three R) ≠ stop G) :
    let a := R.M.atIndex U L
    let b := physicalAddr R a (root R a H i)
    ∃ r J, r < L ∧ G.col y (three R) = oldSymbol G (G.col A r) ∧
      f.At s b (R.S R.zero) (owner R (R.M.atIndex U r)) J ∧ Step f s (R.M.atIndex U r) b := by
  let a := R.M.atIndex U L
  let b := physicalAddr R a (root R a H i)
  let c := body R a H i
  obtain ⟨col,d,_,res,le⟩ := show let c := body R a H i
                                      let b := physicalAddr R a (root R a H i)
                                      program pr_column R (R.pair (f.p.stateAt s) b) = R.S c ∧
                                        Head R c (owner R a) ∧ f.At s b R.zero (owner R a) (top R c) ∧
                                        program pr_resolve R (R.pair b (program pr_number R a)) = R.S a ∧
                                        ¬owner R a < R.left (answer R c) from by
    subst H; exact rootAt (f:=f) facts s a lt
  have start := (laws R facts _ _ _ (R.S i)).1 lt
  have pos := start.2.2 (by rw [R.s]; exact R.M.lt_next _)
  have h := frontAt R facts _ _ _ _ pos (not_lt.mpr (bounds facts lt).2) start.2.1
  have empty : top R c = R.zero := by
    by_contra ne
    exact past ((isCurrent f y).mpr (.inl (rawOne f facts key (h.1 ne))))
  have ne : program pr_cut R c ≠ R.zero := fun a => nonend (rawZero f facts key ((h.2 empty).2.1 a))
  have read := (h.2 empty).2.2 ne
  have less : R.left (answer R c) < owner R a := (not_lt.mp le).lt_of_ne (fun eq =>
    past ((isCurrent f y).mpr (.inr (((rawParent f facts key read).resolve_right le).mpr eq))))
  have log := unpack f ((table_iff f _).mpr (chartRegistered chart mem e))
  obtain ⟨r,l,u,resolve⟩ := oldIndex facts (R5TRSibling.chain log) src (.inl eq) (sourcePiece facts lt read) less
  have cmp := (log.record facts).increasing facts _ _ l le_rfl
  have back := (collapse R facts _ _ _ _ res cmp).symm.trans resolve
  have cut := d.2.2.2.resolve_left (fun bad => ne bad.1)
  have first : program pr_first R (program pr_cut R c) =
      R.S (R.pair (owner R (R.M.atIndex U r)) (R.right (answer R c))) := by
    rw [←u,R.pair_unpair]; exact cut
  refine ⟨r,R.right (answer R c),l,?_,?_,c,_,col,first,back⟩
  · rw [pigmentAt f facts (key _) read,tint,if_pos less,u,atName facts chart mem e log l]; rfl
  have addr := slot_of_column R facts col (program pr_skip R c)
  rw [←(firstLaw R facts _).2.2.2,first] at addr
  rw [←d.2.2.1 empty]
  exact addr
end
end R5TRMixed
