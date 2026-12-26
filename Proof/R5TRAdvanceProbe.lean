import R5TRAdvancePeel
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 3000
namespace R5TRAdvance.Native
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRRegistration
open Primrec (fst snd const)
open R4Validity (enc)
open TBMS.Native (Expr)
noncomputable section
open TBMS.Native (Entry Column)
open TBMSY.BTBMS.NER.Raw (retain)
open R5TRPropagate (zeros profile limit entry)

theorem probe (r d : ℕ) (l q : List Entry) (i : ℕ)
    (lo : retain r d (l.take i) q = [])
    (hi : i < l.length → retain r d (l.take (i+1)) q ≠ []) :
    (retain r d l q).head? = l[i]? := by
  induction l,q using TBMSY.BTBMS.NER.Raw.retain.induct r d generalizing i with
  | case1 => simp [retain]
  | case2 => cases i <;> simp_all [retain]
  | case3 a l b q h ih =>
    rw [retain,h]
    cases i with
    | zero => exact (hi (by simp) (by simp [retain,h])).elim
    | succ i =>
      rw [List.getElem?_cons_succ]
      refine ih i ?_ ?_
      · rwa [List.take_succ_cons,retain,h] at lo
      simpa only [List.length_cons,Nat.succ_lt_succ_iff,List.take_succ_cons,retain,h] using hi
  | case4 a l b q h ih =>
    rw [retain,h]
    cases i with
    | zero => exact (hi (by simp) (by simp [retain,h])).elim
    | succ i =>
      rw [List.getElem?_cons_succ]
      refine ih i ?_ ?_
      · rwa [List.take_succ_cons,retain,h] at lo
      simpa only [List.length_cons,Nat.succ_lt_succ_iff,List.take_succ_cons,retain,h] using hi
  | case5 a l b q h ih =>
    rw [retain,h]
    refine ih i ?_ ?_
    · cases i with
      | zero => simp [retain]
      | succ i => rw [List.take_succ_cons,retain,h] at lo; exact lo
    intro h' eq
    exact hi h' (by rw [List.take_succ_cons,retain,h]; exact eq)

theorem bare (r d : ℕ) (l q : List Entry) (i : ℕ) (lo : i ≤ zeros l)
    (seen : ∃ e ∈ q, e.2 ≠ Expr.nil) : retain r d (l.take i) q = [] := by
  induction i generalizing l q with
  | zero => simp [retain]
  | succ i ih =>
    cases l with
    | nil => simp [retain]
    | cons a l =>
      have z : a.2 = Expr.nil := by
        by_contra h; simp [zeros,h] at lo
      simp only [zeros,List.foldr_cons,z,if_true,Nat.succ_le_succ_iff] at lo
      cases q with
      | nil => simp at seen
      | cons b q =>
        rw [List.take_succ_cons,retain,z]
        cases b with
        | mk u e =>
          cases e with
          | nil =>
            apply ih l q lo
            obtain ⟨w,m,h⟩ := seen
            exact ⟨w,(List.mem_cons.mp m).resolve_left (fun eq => h (eq ▸ rfl)),h⟩
          | snoc e c =>
            have cmp : TBMS.Native.cmp (TBMSY.BTBMS.NER.Raw.raise r d Expr.nil) (e.snoc c) = .lt := by
              rw [TBMS.Native.cmp,TBMS.Native.expr_comparators,Expr.columns]; cases e.columns <;> rfl
            simp only [cmp]; exact ih l _ lo seen

/-- Test the consumed prefix directly with the unmodified two-cursor program. -/
theorem pr_prefix : Primrec (fun z : ℕ × List Entry => z.2.take z.1) := Primrec.list_take.comp fst snd
section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def part (u k : N) := program pr_prefix R (R.pair k (program pr_entries R u))

def Fits (x n y i a t : N) :=
  cursor R (R.S (program pr_number R a)) (sub R (program pr_number R t) (program pr_number R a))
    (part R y i) (part R x n) = R.zero

def LocalTest (w t n a x y i : N) :=
  program pr_column R (R.pair w t) = R.S x → program pr_column R (R.pair w a) = R.S y →
  Fits R x n y i a t → (i < program pr_count R y → ¬Fits R x n y (R.S i) a t) →
  current R w (R.pair t n) a = entry R y i
end

theorem clear (l : List Entry) : encode l = 0 ↔ l = [] :=
  @encode_injective _ _ |>.eq_iff (a:=l) (b:=[])

theorem localStd (w t n a x y i : ℕ) : LocalTest U w t n a x y i := by
  unfold LocalTest Fits cursor part sub current R5TRPropagate.entry
  track_std
  simp only [some_iff,clear,encode_nat]
  intro cx cy lo hi
  simp only [residual, unpair (α:=Addr) (β:=ℕ),ofNat_nat,lPair,rPair,respond,row,cx,cy,Option.getD_some]
  exact congrArg encode (probe _ _ _ _ i lo hi)

variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred) (facts : Facts M)
include facts in
theorem localTest (w t n a x y i : M.N) : LocalTest R w t n a x y i := by
  have r := transfer facts R (P:=fun B z => LocalTest B (B.left (B.left (B.left z)))
    (B.right (B.left (B.left z))) (B.left (B.right (B.left z))) (B.right (B.right (B.left z)))
    (B.left (B.right z)) (B.left (B.right (B.right z))) (B.right (B.right (B.right z))))
    (by unfold LocalTest Fits cursor part sub current R5TRPropagate.entry; track_pr)
    (fun _ => localStd _ _ _ _ _ _ _)
    (R.pair (R.pair (R.pair w t) (R.pair n a)) (R.pair x (R.pair y i)))
  simp only [R.left_pair,R.right_pair] at r
  exact r

include facts in
theorem initial (x n y a t : M.N) (lt : limit R x < n) (len : n ≤ program pr_count R x) :
    Fits R x n y (limit R y) a t := by
  have r := transfer facts R (P:=fun B z =>
    let x := B.left (B.left z)
    let n := B.right (B.left z)
    let y := B.left (B.right z)
    limit B x < n → ¬program pr_count B x < n →
      Fits B x n y (limit B y) (B.left (B.right (B.right z))) (B.right (B.right (B.right z))))
    (by dsimp only; unfold Fits cursor part sub limit; track_pr) (by
      intro z
      dsimp only [Fits,cursor,part,sub,limit]
      track_std
      simp only [clear,encode_nat]
      intro less le
      apply bare _ _ _ _ _ le_rfl
      let l := (ofNat Column (U.left (U.left z))).entries
      have bound : zeros l < l.length := less.trans_le (le_of_not_gt le)
      refine ⟨l[zeros l],List.mem_of_getElem? (i:=zeros l) (by rw [List.getElem?_take,if_pos less,List.getElem?_eq_getElem bound]),?_⟩
      intro eq
      exact (profile l).2.1 (by rw [List.getElem?_eq_getElem bound,Option.map_some,eq]))
    (R.pair (R.pair x n) (R.pair y (R.pair a t)))
  simp only [R.left_pair,R.right_pair] at r
  exact r lt (not_lt.mpr len)
end
end R5TRAdvance.Native
