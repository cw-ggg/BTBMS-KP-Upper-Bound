import R5TRTrackOrigin
set_option autoImplicit false
namespace R5TRTrack
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
noncomputable section

variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)

theorem view (x : M.N) : x = R.zero ∨ ∃ y, x = R.S y := by
  rw [R.z,R.s]
  have ad : Geo.Ad R.M (fun x => ¬x = 0 → ∃ y, x = R.M.S y) :=
    (R.M.idFn.eq (R.M.K 0)).neg.imp (R.M.ex (p := fun x y => x = R.M.S y)
      (fun hx hy => hx.eq hy.succ))
  exact or_iff_not_imp_left.mpr (R.M.ind ad (fun h => (h rfl).elim) (fun i _ _ => ⟨i,rfl⟩) x)

theorem unpackNode (x : M.N) : x = R.zero ∨ ∃ y z, x = sn R y z := by
  rcases view R x with e|⟨y,rfl⟩
  · exact .inl e
  exact .inr ⟨R.left y,R.right y,by rw [sn,R.pair_unpair]⟩

theorem markCases (facts : Facts M) (k x : M.N) :
    mark R k x = R.zero ∨ ∃ r t b l s, mark R k x = marked R r t b l s := by
  rcases unpackNode R (mark R k x) with e | ⟨r,y,hy⟩
  · exact .inl e
  let t := R.left y
  let b := R.left (R.right y)
  let l := R.left (R.right (R.right y))
  let u := R.right (R.right (R.right y))
  have h : mark R k x = sn R r (R.pair t (R.pair b (R.pair l u))) := by
    simp only [t,b,l,u,R.pair_unpair,hy]
  rcases flag R facts k x r t b l u h with v|v
  · exact .inr ⟨r,t,b,l,false,by rw [h,v]⟩
  · exact .inr ⟨r,t,b,l,true,by rw [h,v]⟩

/-- Standard numerical agreement of any two search-free implementations is
sufficient for equality at *all* model inputs, including nonstandard addresses. -/
theorem agree (facts : Facts M) {F H : Raw.Func} (f : Raw.PR F) (h : Raw.PR H)
    (e : ∀ i, F U i = H U i) : ∀ i, F R i = H R i := transfer facts R (f.eq h) e

variable {R} {G : Local.Ground M} {m : ℕ}

theorem Path.action (P : Path R m G) (facts : Facts M) (i : M.N) :
    P.stateAt i ≠ R.zero ∧
    exec R R.zero (P.stateAt i) (P.indexAt i) = R.S (P.stateAt (G.succ i)) := by
  apply (exactMove R facts _ _ _).mp
  rw [←P.pack]
  exact P.checked i

theorem Path.readResidual (P : Path R m G) (facts : Facts M) (i : M.N)
    {a c k h : M.N} (col : program pr_column R (R.pair (P.stateAt i) a) = R.S c)
    (slot : program pr_first R (program pr_cut R c) = R.S (R.pair k h)) :
    ∃ b d, Link R (P.stateAt i) a b ∧ program pr_column R (R.pair (P.stateAt i) b) = R.S d ∧
      k = R.S (program pr_number R b) ∧ program pr_number R b < program pr_number R a :=
  register R facts (P.valid i) col slot

/-- Extend from a given physical mother, checking the new slot against that
very mother's address. No equality of mere row words enters the test. -/
theorem Record.attach {P : Path R m G} (T : Record P) {a c k h q : M.N}
    (col : program pr_column R (R.pair T.source a) = R.S c)
    (slot : program pr_first R (program pr_cut R c) = R.S (R.pair k h))
    (parent : k = R.S q) (atRoot : program pr_resolve R (R.pair a q) = R.S T.tip) :
    ∃ U : Record P, U.time = T.time ∧ U.last = R.M.S T.last ∧ U.tip = a ∧
      ∀ j, j ≤ T.last → U.key j = T.key j :=
  T.append _ ⟨c,k,h,q,col,slot,parent,atRoot⟩

/-- In a uniformly raised subtree, every output slot has an actual source
at precisely the same nested route. Both coordinates are recovered. -/
theorem copyOrigin (facts : Facts M) (r d x s : M.N)
    (has : program pr_slot R (R.pair (raiseE R r d x) s) ≠ R.zero) :
    ∃ v h, program pr_slot R (R.pair x s) = R.S (R.pair v h) ∧
      program pr_slot R (R.pair (raiseE R r d x) s) =
        R.S (R.pair (shift R r d v) (raiseE R r d h)) := by
  rcases unpackNode R (program pr_slot R (R.pair x s)) with e|⟨v,h,g⟩
  · exact (has ((copyAt R facts r d x s R.zero R.zero).1.mpr e)).elim
  exact ⟨v,h,g,(copyAt R facts r d x s v h).2 g⟩

/-- A frozen log never reuses a physical number, even at nonstandard indices. -/
theorem Record.increasing {P : Path R m G} (T : Record P) (facts : Facts M)
    (i j : M.N) (a : i < j) (b : j ≤ T.last) :
    program pr_number R (T.addr i) < program pr_number R (T.addr j) := by
  let numberAt (k) := program pr_number R (T.addr k)
  have f : Geo.Fn R.M numberAt :=
    (internal R (program_pr pr_number)).comp ((R.M.K T.log).idx R.M.idFn)
  let p (k : M.N) := i < k → k ≤ T.last → numberAt i < numberAt k
  have ad : Geo.Ad R.M p := ((R.M.K i).lt R.M.idFn).imp
    ((R.M.idFn.le (R.M.K T.last)).imp ((R.M.K (numberAt i)).lt f))
  refine R.M.ind ad (fun h => (not_lt.mpr (R.M.zero i) h).elim) ?_ j a b
  intro k ih l u
  have h := (R.M.next _ _).mp u
  obtain ⟨_,_,_,q,_,_,_,e⟩ := T.chain k h
  have step : numberAt k < numberAt (R.M.S k) := (preserve R facts R.zero _ _ q e).2.1
  rcases R.M.cleave l with g|g
  · exact (ih g h.le).trans step
  rw [g]; exact step
end
end R5TRTrack
