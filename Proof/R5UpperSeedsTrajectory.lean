import R5UpperSeedsNative

/-! Project an internal history path to a real of actual native snoc-tree
states, with an internal witness to the ordinary fs rule at each step. -/
set_option autoImplicit false
namespace R5UpperSeeds
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable
open R4Forest.Histories (value)
open Nat.Partrec (Code)

/-- On the pair (state, index) and the next state. -/
def move (a b : ℕ) := ofNat Expr a.unpair.1 ≠ .nil ∧
  TBMSY.BTBMS.NER.Raw.fs (ofNat Expr a.unpair.1) a.unpair.2 = some (ofNat Expr b)

open Primrec in
theorem move_pr : PrimrecRel move := by
  have a := Primrec.unpair.comp (fst (α := ℕ) (β := ℕ))
  have x := (Primrec.ofNat Expr).comp (fst.comp a)
  exact (Primrec.eq.comp x (const Expr.nil)).not.and
    (Primrec.eq.comp (R5KProgram.pr_fs.comp x (snd.comp a))
      (option_some.comp ((Primrec.ofNat Expr).comp snd)))

noncomputable def moveCode : Code := Classical.choose (decision_exists move_pr)

theorem moveTest : Decision moveCode move := Classical.choose_spec (decision_exists move_pr)

def state (i : ℕ) := encode (R5UpperKernel.decode (((value i).map Words.pack).getD []))

theorem state_pr : Primrec state := Primrec.encode.comp (R5UpperKernel.pr_decode.comp
  (Primrec.option_getD.comp R5UpperKernel.value_pr (Primrec.const [])))

theorem readState {i : ℕ} {x : BTBMS.Forest} (h : value i = some x) :
    state i = encode (R4Validity.enc x) := by simp [state,h,R5UpperKernel.decode_pack]

def start (m : ℕ) := encode (TBMSY.BTBMS.NER.Raw.limitChild m)

theorem readStart (m : ℕ) : state (zeroStep m) = start m := by
  rw [readState (zeroStep_value m),R4Validity.enc_seed]; rfl

theorem readMove {i j : ℕ} (h : follows i j) : ∃ n, move (Nat.pair (state i) n) (state j) := by
  obtain ⟨x,y,hi,hj,ne,n,e⟩ := next_native h
  refine ⟨n,?_⟩
  rw [move,Nat.unpair_pair,readState hi,readState hj,ofNat_encode,ofNat_encode]
  exact ⟨ne,e⟩

theorem transferEx {M : Model} (facts : Facts M) [LinearOrder M.N] [Zero M.N]
    (R : RawModel M.pred) {P : Raw.Pred} (t : Raw.PRPred P)
    (ok : ∀ i, ∃ j, P RawModel.standardModel (Nat.pair i j)) :
    ∀ i, ∃ j, P R (R.pair i j) := by
  obtain ⟨a,h,v⟩ := t
  have yes : ∀ i, ∃ j, standard (indexOf a) i j := by
    intro i
    obtain ⟨j,g⟩ := ok i
    exact ⟨j,(RawModel.standardModel.test _ _ _).mpr ((v _ _).mpr g)⟩
  intro i
  obtain ⟨j,e⟩ := facts ⟨a,h,yes⟩ i
  exact ⟨j,(v R _).mp ((R.test a i j).mp e)⟩

variable {M : Model}

theorem move_model (facts : Facts M) [LinearOrder M.N] [Zero M.N]
    (R : RawModel M.pred) {F : Raw.Func} (h : Raw.PR F)
    (v : ∀ i, F RawModel.standardModel i = state i) (i j : M.N) (a : M.pred scanIndex i j) :
    ∃ n, M.pred (indexOf moveCode) (R.pair (F R i) n) (F R j) := by
  let x := Raw.PR.id.left.left
  let y := Raw.PR.id.left.right
  have law := (x.rel y native.test.1).imp
    (((h.comp x).pair Raw.PR.id.right).rel (h.comp y) moveTest.1)
  have tr := transferEx facts R law (by
    intro t
    let U := RawModel.standardModel
    have ex : ∃ n, follows (U.left t) (U.right t) →
        move (Nat.pair (state (U.left t)) n) (state (U.right t)) := by
      by_cases g : follows (U.left t) (U.right t)
      · obtain ⟨n,e⟩ := readMove g
        exact ⟨n,fun _ => e⟩
      exact ⟨0,fun e => (g e).elim⟩
    obtain ⟨n,ok⟩ := ex
    refine ⟨n,?_⟩
    change standard (indexOf native.e) (U.left (U.left (U.pair t n)))
      (U.right (U.left (U.pair t n))) → standard (indexOf moveCode)
        (U.pair (F U (U.left (U.left (U.pair t n)))) (U.right (U.pair t n)))
        (F U (U.right (U.left (U.pair t n))))
    rw [U.left_pair,U.right_pair,native.test.exact,moveTest.exact]
    change follows _ _ → move (Nat.pair (F RawModel.standardModel _) n) (F RawModel.standardModel _)
    rw [v,v]
    exact ok)
  obtain ⟨n,law'⟩ := tr (R.pair i j)
  simp only [R.left_pair,R.right_pair] at law'
  exact ⟨n,law' a⟩

/-- No histories, canonical-name test, comparison or induction predicate
occurs in this formula. -/
def Trajectory (m : ℕ) (G : Local.Ground M) :=
  ∃ (f : M.N → M.N) (u : M.R), (∀ i x, M.lower (G.pack i x) u ↔ f i = x) ∧
    f G.zero = num G.ar.raw (start m) ∧
    ∀ i, ∃ n, M.pred (indexOf moveCode) (G.pack (f i) n) (f (G.succ i))

theorem project (facts : Facts M) {m : ℕ} (G : Local.Ground M) (a : native.Run m G) :
    Trajectory m G := by
  obtain ⟨F,hF,vF⟩ := compile state_pr
  obtain ⟨f,u,g,sf,t⟩ := a
  letI := M.num
  let A := G.ar
  have mem : Reals M (setOfReal M u) := ⟨u,rfl⟩
  obtain ⟨ord,z,R,sets⟩ := RawModel.of_raw A.raw A.linear A.zero A.succ A.pred (A.model.ti_with mem)
  obtain ⟨e₀,e₁,e₂⟩ := History.raw_agree A.raw R.toRaw
  have fn : Geo.Fn R.M f := by
    have ad : Geo.Ad R.M (setOfReal M u) := by rw [Geo.Ad,sets]; exact Definable.predicate _ _
    apply R.M.graph
    intro x y hx hy
    apply (ad.subst (Geo.Fn.pair hx hy)).of_eq
    intro i
    rw [←R.p,←e₂]
    exact g _ _
  have good := ((internal R hF).comp (fn.comp R.M.left_fn)).eq R.M.right_fn
  rw [Geo.Ad,sets] at good
  obtain ⟨v,b⟩ := A.model.closed mem good
  refine ⟨fun i => F R (f i),v,?_,?_,?_⟩
  · intro i x
    change setOfReal M v (A.raw.pair i x) ↔ _
    simp only [b,e₂,R.p,R.M.fst,R.M.snd]
  · have numEq (k) : num A.raw k = num R.toRaw k := by
      induction k with
      | zero => exact e₀
      | succ k ih => rw [num,num,ih,e₁]
    change F R (f G.zero) = _
    rw [sf]
    change F R (num A.raw _) = num A.raw _
    rw [numEq,numEq]
    have cmp := (hF.comp (Codes.numeral (zeroStep m))).eq (Codes.numeral (start m))
    exact transfer facts R cmp (fun _ => by
      simp only [vF,show RawModel.standardModel.toRaw = Raw.standardModel from rfl,
        num_nat,readStart]) R.zero
  · intro i
    unfold Local.Ground.pack
    rw [show G.ar.raw.pair = R.pair from e₂]
    exact move_model facts R hF vF _ _ (t i)

/-- A sufficient remaining obligation in the object arithmetic of S. -/
theorem fromNative (h : ∀ m, 2 ≤ m → ∀ (M : Model) (G : Local.Ground M),
    RealClock.Scheme G → HasW G → Facts M → ¬ Trajectory m G) : PerSeed :=
  perSeed fun m hm _ G sch w f a => h m hm _ G sch w f (project f G a)

end R5UpperSeeds
