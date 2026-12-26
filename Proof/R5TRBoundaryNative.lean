import R5TRAdvanceBoundary
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 4000
namespace R5TRBoundary
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRRegistration R5TRAdvance.Native
open TBMS.Native (Expr Entry Column)
open TBMSY.BTBMS.NER.Raw (retain)
open R5TRPropagate (zeros limit entry)
noncomputable section

theorem strip (r d : ℕ) (l q : List Entry) (n : ℕ) (lo : zeros q < n) (hi : n ≤ q.length) :
    retain r d l (q.take n) = retain r d (l.drop (zeros l)) ((q.take n).drop (zeros q)) := by
  induction l generalizing q n with
  | nil => simp [retain]
  | cons a l ih =>
    induction q generalizing n with
    | nil => simp [zeros] at lo hi; omega
    | cons b q ih' =>
      cases n with
      | zero => omega
      | succ n =>
        have big : n ≤ q.length := Nat.le_of_succ_le_succ hi
        rw [List.take_succ_cons]
        obtain ⟨v,H⟩ := a
        obtain ⟨w,J⟩ := b
        cases H <;> cases J
        · simp only [zeros,List.foldr_cons,if_true,Nat.succ_lt_succ_iff] at lo
          simp only [zeros,List.foldr_cons,if_true,List.drop_succ_cons,retain]
          exact ih q n lo big
        · rename_i e c
          have cmp : TBMS.Native.cmp (TBMSY.BTBMS.NER.Raw.raise r d Expr.nil) (e.snoc c) = .lt := by
            rw [TBMS.Native.cmp,TBMS.Native.expr_comparators,Expr.columns]; cases e.columns <;> rfl
          rw [retain,cmp]
          exact ih _ (n+1) lo hi
        · rename_i e c
          have cmp : TBMS.Native.cmp (TBMSY.BTBMS.NER.Raw.raise r d (e.snoc c)) .nil = .gt := by
            rw [TBMS.Native.cmp,TBMS.Native.expr_comparators,TBMSY.BTBMS.NER.Raw.raised_columns,Expr.columns,Expr.columns]
            cases e.columns <;> rfl
          simp only [zeros,List.foldr_cons,if_true,Nat.succ_lt_succ_iff] at lo
          rw [retain,cmp]
          exact ih' n lo big
        · simp [zeros]

theorem short (r d : ℕ) (l q : List Entry) : (retain r d l q).length ≤ l.length := by
  induction l,q using TBMSY.BTBMS.NER.Raw.retain.induct r d with
  | case1 | case2 => simp [retain]
  | case3 _ _ _ _ g h | case4 _ _ _ _ g h => rw [retain,g]; exact h.trans (Nat.le_succ _)
  | case5 _ _ _ _ g h => rw [retain,g]; exact h

theorem prefixIff (r d : ℕ) (l q : List Entry) (k : ℕ) (hk : k < l.length) :
    retain r d (l.take (k+1)) q = [] ↔ k + (retain r d l q).length < l.length := by
  induction l,q using TBMSY.BTBMS.NER.Raw.retain.induct r d generalizing k with
  | case1 => simp at hk
  | case2 => simp [retain]; omega
  | case3 a l b q h ih | case4 a l b q h ih =>
    rw [List.take_succ_cons,retain,h,retain,h,List.length_cons]
    cases k with
    | zero =>
      simp only [List.take_zero,retain,true_iff,Nat.zero_add]
      exact Nat.lt_succ_of_le (short ..)
    | succ k => rw [ih k (Nat.lt_of_succ_lt_succ hk)]; rw [Nat.succ_add,Nat.succ_lt_succ_iff]
  | case5 a l b q h ih =>
    rw [List.take_succ_cons,retain,h,retain,h]
    simpa only [List.take_succ_cons] using ih k hk

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def dropRow (y j : N) := program pr_drop R (R.pair j (program pr_entries R y))

def scan (r d x y n i j : N) := cursor R r d (dropRow R y j)
  (program pr_drop R (R.pair i (part R x n)))

def Endpoints (r d x y n j k : N) :=
  let full := cursor R r d (program pr_entries R y) (part R x n)
  (limit R x < n → ¬program pr_count R x < n →
    full = scan R r d x y n (limit R x) (limit R y)) ∧
  scan R r d x y n n j = dropRow R y j ∧
  (full = dropRow R y j → k < program pr_count R y →
    (cursor R r d (part R y (R.S k)) (part R x n) = R.zero ↔ k < j))
end

theorem endpointsStd (r d x y n j k : ℕ) : Endpoints U r d x y n j k := by
  unfold Endpoints scan dropRow cursor part limit
  track_std
  simp only [encode_injective.eq_iff,encode_nat,clear]
  refine ⟨fun lo hi => strip _ _ _ _ _ lo (le_of_not_gt hi),?_,?_⟩
  · rw [List.drop_eq_nil_of_le (as:=((ofNat Column x).entries.take n)) (by rw [List.length_take]; exact min_le_left ..)]
    cases (ofNat Column y).entries.drop j <;> rw [retain]
  intro h hk
  rw [prefixIff _ _ _ _ _ hk,h,List.length_drop]
  omega

variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred) (facts : Facts M)
include facts in
theorem endpoints (r d x y n j k : M.N) : Endpoints R r d x y n j k := by
  have t := transfer facts R (P:=fun B z => Endpoints B (B.left (B.left (B.left z)))
    (B.right (B.left (B.left z))) (B.left (B.right (B.left z))) (B.right (B.right (B.left z)))
    (B.left (B.right z)) (B.left (B.right (B.right z))) (B.right (B.right (B.right z))))
    (by unfold Endpoints scan dropRow cursor part limit; track_pr) (fun _ => endpointsStd _ _ _ _ _ _ _)
    (R.pair (R.pair (R.pair r d) (R.pair x y)) (R.pair n (R.pair j k)))
  simp only [R.left_pair,R.right_pair] at t
  exact t

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (B : RawModel W)

def Step (r d x y n i j u v : N) :=
  let run := scan B r d x y n
  let X := B.right u
  let Y := raiseE B r d (B.right v)
  i < n → entry B x i = B.S u →
  (entry B y j = B.zero → run i j = run (B.S i) j) ∧
  (entry B y j = B.S v →
    (Before B X Y → run i j = run (B.S i) j) ∧
    (X = Y → run i j = run (B.S i) (B.S j)) ∧
    (Before B Y X → run i j = run i (B.S j)))
end

theorem stepStd (r d x y n i j u v : ℕ) : Step U r d x y n i j u v := by
  unfold Step scan dropRow cursor part R5TRPropagate.entry Before raiseE
  track_std
  have none (o : Option Entry) : encode o = 0 ↔ o = none := @encode_injective _ _ |>.eq_iff (a:=o) (b:=none)
  simp only [some_iff,encode_injective.eq_iff,none,unpair (α:=ℕ) (β:=Expr),ofNat_nat]
  intro lt h
  have cons {l : List Entry} {k : ℕ} {a : Entry} (m : l[k]? = some a) : l.drop k = a :: l.drop k.succ := by
    obtain ⟨le,eq⟩ := List.getElem?_eq_some_iff.mp m
    rw [List.drop_eq_getElem_cons le,eq]
  have e := cons (show ((ofNat Column x).entries.take n)[i]? = some (U.left u, ofNat Expr (U.right u)) by
    rw [List.getElem?_take,if_pos lt]; exact h)
  rw [e]
  constructor
  · intro t
    rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp t),retain,retain]
  intro t
  rw [cons t,retain]
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro z
    split
    · rename_i g
      exact (irrefl (r:=TBMS.Native.ExprLt) _ (IsTrans.trans (r:=TBMS.Native.ExprLt) _ _ _ z g)).elim
    · rename_i g
      rw [(TBMS.Native.cmp_eq_iff _ _).mp g] at z
      exact (irrefl (r:=TBMS.Native.ExprLt) _ z).elim
    · rfl
  · intro z
    rw [z,ofNat_encode,(TBMS.Native.cmp_eq_iff _ _).mpr rfl]
  · intro z
    rw [z]

include facts in
theorem step (r d x y n i j u v : M.N) : Step R r d x y n i j u v := by
  have t := transfer facts R (P:=fun B z => Step B (B.left (B.left (B.left z)))
    (B.right (B.left (B.left z))) (B.left (B.right (B.left z))) (B.right (B.right (B.left z)))
    (B.left (B.right z)) (B.left (B.left (B.right (B.right z)))) (B.right (B.left (B.right (B.right z))))
    (B.left (B.right (B.right (B.right z)))) (B.right (B.right (B.right (B.right z)))))
    (by unfold Step scan dropRow cursor part R5TRPropagate.entry Before raiseE; track_pr)
    (fun _ => stepStd _ _ _ _ _ _ _ _ _)
    (R.pair (R.pair (R.pair r d) (R.pair x y)) (R.pair n (R.pair (R.pair i j) (R.pair u v))))
  simp only [R.left_pair,R.right_pair] at t
  exact t
end
end R5TRBoundary
