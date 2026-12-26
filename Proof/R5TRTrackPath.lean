import R5TRTrackBase
set_option autoImplicit false
namespace R5TRTrack
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R4Forest.Histories (value represented)
open R5UpperKernel (weakCode weak_test weakIndex)
noncomputable section

theorem pr_extend : Primrec (fun a : ℕ × ℕ => extend a.1 a.2) := by
  have p := Primrec.option_getD.comp (Primrec.decode (α := ℕ × List ℕ))
    (Primrec.const (0,[]))
  exact Primrec.encode.comp ((Primrec.fst.comp (p.comp Primrec.fst)).pair
    (Primrec.list_append.comp (Primrec.snd.comp (p.comp Primrec.fst))
      (Primrec.list_cons.comp Primrec.snd (Primrec.const []))))

theorem pr_cmpPair : Primrec (fun a : Expr × Expr => TBMS.Native.cmp a.1 a.2) :=
  pr_cmp.comp Primrec.fst Primrec.snd

theorem forward_nat (i n y : ℕ) (h : weak i i) (a : move (Nat.pair (state i) n) y) :
    weak (extend i n) (extend i n) ∧ state (extend i n) = y ∧
    TBMS.Native.cmp (ofNat Expr y) (ofNat Expr (state i)) = .lt := by
  obtain ⟨x,_,hx,_,_⟩ := h
  rw [R5UpperSeeds.move,Nat.unpair_pair,readState hx,ofNat_encode] at a
  have v := BTBMS.Closure.std_inL ((represented _).mpr ⟨i,hx⟩)
  have ne : x ≠ BTBMS.Tree.empty := fun e => a.1 (e ▸ R4Validity.enc_empty)
  rw [R4Validity.fs_eq v] at a
  obtain ⟨b,u,e⟩ := Option.map_eq_some_iff.mp a.2
  have hb : value (extend i n) = some b := by
    rw [extend_value hx,←BTBMS.Scan.expand_eq_paperOp ne v.1 v.2.1,u]
  refine ⟨(weak_iff hb hb).mpr le_rfl,?_,?_⟩
  · rw [readState hb,e,encode_ofNat]
  · rw [readState hx,ofNat_encode,←e]
    exact (R4Validity.lt_iff b x).mpr (BTBMS.Closure.expand_lt ne v.1 v.2.1 u)

variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)

def Valid (x : M.N) := ∃ i, M.pred weakIndex i i ∧ program state_pr R i = x

theorem valid_ad : Geo.Ad R.M (Valid R) :=
  R.M.ex (p := fun x i => M.pred weakIndex i i ∧ program state_pr R i = x)
    (fun hx hi => (R.relation _ hi hi).and (((internal R (program_pr state_pr)).comp hi).eq hx))

theorem forward (facts : Facts M) {x n y : M.N} (h : Valid R x)
    (a : M.pred (indexOf moveCode) (R.pair x n) y) :
    Valid R y ∧ program pr_cmpPair R (R.pair y x) = num R.toRaw (encode Ordering.lt) := by
  obtain ⟨i,hi,rfl⟩ := h
  let j := Raw.PR.id.left.left
  let k := Raw.PR.id.left.right
  let b := Raw.PR.id.right
  have st := (program_pr state_pr).comp j
  have nx := (program_pr pr_extend).comp (j.pair k)
  have law := (j.rel j weak_test.1).imp (((st.pair k).rel b moveTest.1).imp
    ((nx.rel nx weak_test.1).and ((((program_pr state_pr).comp nx).eq b).and
      (((program_pr pr_cmpPair).comp (b.pair st)).eq (Codes.numeral (encode Ordering.lt))))))
  have u := transfer facts R law (by
    intro z
    simp only [weak_test.exact,moveTest.exact]
    track_std
    exact fun a b => let w := forward_nat _ _ _ a b; ⟨w.1,w.2.1,congrArg encode w.2.2⟩) (R.pair (R.pair i n) y)
  simp only [R.left_pair,R.right_pair] at u
  obtain ⟨q,w,t⟩ := u hi a
  exact ⟨⟨_,q,w⟩,t⟩

theorem start_valid (facts : Facts M) (m : ℕ) : Valid R (num R.toRaw (start m)) := by
  have i := Codes.numeral (zeroStep m)
  have law := (i.rel i weak_test.1).and (((program_pr state_pr).comp i).eq (Codes.numeral (start m)))
  have h := transfer facts R law (by
    intro z
    simp only [weak_test.exact]
    track_std
    exact ⟨(weak_iff (zeroStep_value m) (zeroStep_value m)).mpr le_rfl,readStart m⟩) R.zero
  exact ⟨_,h⟩

structure Path (m : ℕ) (G : Local.Ground M) where
  stateAt : M.N → M.N
  indexAt : M.N → M.N
  graph : M.R
  indices : M.R
  states : ∀ i x, M.lower (G.pack i x) graph ↔ stateAt i = x
  choices : ∀ i n, M.lower (G.pack i n) indices ↔ indexAt i = n
  startEq : stateAt G.zero = num G.ar.raw (start m)
  checked : ∀ i, M.pred (indexOf moveCode) (G.pack (stateAt i) (indexAt i)) (stateAt (G.succ i))
  pack : G.ar.raw.pair = R.pair
  zero : G.ar.raw.zero = R.zero
  succ : G.ar.raw.S = R.S
  valid : ∀ i, Valid R (stateAt i)
  down : ∀ i, program pr_cmpPair R (R.pair (stateAt (G.succ i)) (stateAt i)) =
    num R.toRaw (encode Ordering.lt)

omit [LinearOrder M.N] [Zero M.N] in
theorem readGraph {m : ℕ} {G : Local.Ground M} (facts : Facts M)
    (f : M.N → M.N) (u : M.R) (g : ∀ i x, M.lower (G.pack i x) u ↔ f i = x)
    (sf : f G.zero = num G.ar.raw (start m))
    (t : ∀ i, ∃ n, M.pred (indexOf moveCode) (G.pack (f i) n) (f (G.succ i))) :
    ∃ (_ : LinearOrder M.N) (_ : Zero M.N) (B : RawModel M.pred) (P : Path B m G),
      P.stateAt = f ∧ P.graph = u := by
  letI := M.num
  let A := G.ar
  have mem : Reals M (setOfReal M u) := ⟨u,rfl⟩
  obtain ⟨ord,z,B,sets⟩ := RawModel.of_raw A.raw A.linear A.zero A.succ A.pred (A.model.ti_with mem)
  obtain ⟨e₀,e₁,e₂⟩ := History.raw_agree A.raw B.toRaw
  have fn : Geo.Fn B.M f := by
    have ad : Geo.Ad B.M (setOfReal M u) := by rw [Geo.Ad,sets]; exact Definable.predicate _ _
    apply B.M.graph
    intro x y hx hy
    apply (ad.subst (Geo.Fn.pair hx hy)).of_eq
    intro i
    rw [←B.p,←e₂]
    exact g _ _
  let rel (i n : M.N) := M.pred (indexOf moveCode) (B.pair (f i) n) (f (B.M.S i))
  have rel_ad : Geo.Bin B.M rel := by
    intro i n hi hn
    apply (B.relation (indexOf moveCode) ((fn.comp hi).pair hn) (fn.comp hi.succ)).of_eq
    intro k
    rw [←B.p]
  obtain ⟨w,hw,h⟩ := B.M.pick rel_ad (by
    intro i
    unfold rel
    rw [←e₂,←B.s,←e₁]
    exact t i)
  have good := (hw.comp B.M.left_fn).eq B.M.right_fn
  rw [Geo.Ad,sets] at good
  obtain ⟨v,b⟩ := A.model.closed mem good
  have numEq (k) : num A.raw k = num B.toRaw k := by
    induction k with
    | zero => exact e₀
    | succ k ih => rw [num,num,ih,e₁]
  have init : f 0 = num B.toRaw (start m) := by rw [←B.z,←e₀,←numEq]; exact sf
  have all : ∀ i, Valid B (f i) := B.M.ind ((valid_ad B).subst fn)
    (init.symm ▸ start_valid B facts m) (fun i ih => (forward B facts ih (h i)).1)
  refine ⟨ord,z,B,⟨f,w,u,v,g,?_,sf,?_,e₂,e₀,e₁,all,?_⟩,rfl,rfl⟩
  · intro i n
    change setOfReal M v (A.raw.pair i n) ↔ _
    simp only [b,e₂,B.p,B.M.fst,B.M.snd]
  · intro i
    unfold Local.Ground.pack Local.Ground.succ
    rw [show G.ar.raw.pair = B.pair from e₂,show G.ar.raw.S = B.S from e₁,B.s]
    exact h i
  · intro i
    unfold Local.Ground.succ
    rw [show G.ar.raw.S = B.S from e₁,B.s]
    exact (forward B facts (all i) (h i)).2

omit [LinearOrder M.N] [Zero M.N] in
theorem read {m : ℕ} {G : Local.Ground M} (facts : Facts M) (a : Trajectory m G) :
    ∃ (_ : LinearOrder M.N) (_ : Zero M.N) (B : RawModel M.pred), Nonempty (Path B m G) := by
  obtain ⟨f,u,g,sf,t⟩ := a
  obtain ⟨ord,z,B,P,_,_⟩ := readGraph facts f u g sf t
  exact ⟨ord,z,B,⟨P⟩⟩

end
end R5TRTrack
