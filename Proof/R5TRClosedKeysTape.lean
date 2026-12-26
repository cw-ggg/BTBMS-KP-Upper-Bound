import R5TRClosedKeysTransfer
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosedKeys
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRAlignment.Frame R5TRRegistration R5TRClock
open R5TRSplit (startAt total part)
open R5TRLastWord (trunk)
open R5UpperKernel (weakIndex weak_test)
open R4Validity (enc)
open TBMS.Native (Expr ExprLt)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {X : Type} {Γ : Ctx M X}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {m : ℕ} {path : R5TRClock.Path m G}
  (f : Frame path R)
open R5TRClosed (pr_norm physicalAddr record firstPool pool)
open R5TRSplit (owner root body piece count raw)
open TBMS.Native (Column)
open R5TRReadback (tapes tapes_step tapes_zero mix forest_snoc row_snoc)
open R5TRClosed (lower lowerCol)
def squash (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k+2 => k - d + 2

theorem mapped (d n : ℕ) :
    (tapes (encode (lower d (ofNat Expr n)))).1 = (tapes n).1.map (squash d) ∧
    (tapes (encode (lowerCol d (ofNat Column n)))).2 = (tapes n).2.map (squash d) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp only [expr_zero,col_zero,R5TRClosed.lower,lowerCol,
        show encode Expr.nil = 0 from rfl,show encode Column.nil = 0 from rfl,tapes_zero,List.map_nil,and_self]
    | succ j =>
      have a := ih _ (Nat.lt_succ_of_le (Nat.unpair_left_le j))
      have b := ih _ (Nat.lt_succ_of_le (Nat.unpair_right_le j))
      have c := ih _ (Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le j)))
      rw [tapes_step]
      simp only [mix]
      have hx := expr_snoc j.unpair.1 j.unpair.2
      have hc := col_snoc j.unpair.1 j.unpair.2.unpair.1 j.unpair.2.unpair.2
      rw [Nat.pair_unpair] at hx
      rw [Nat.pair_unpair,Nat.pair_unpair] at hc
      rw [hx,hc,R5TRClosed.lowerSnoc,R5TRClosed.lowerColSnoc,forest_snoc,row_snoc]
      simp only [a.1,a.2,b.2,c.1,List.map_append,List.map_cons,List.map_nil,squash,and_self]


theorem squash_eq (d n : ℕ) : squash d n = min 2 n + (n-2-d) := by
  match n with
  | 0 | 1 | _+2 => simp only [squash]; omega

theorem pr_squash : Primrec (fun z : ℕ × ℕ => squash z.1 z.2) := by
  have h := Primrec.nat_sub.comp (Primrec.snd (α:=ℕ) (β:=ℕ)) (Primrec.const 2)
  refine (Primrec.nat_add.comp (Primrec.nat_sub.comp Primrec.snd h)
    (Primrec.nat_sub.comp h Primrec.fst)).of_eq ?_
  intro z; rw [squash_eq]; omega

section
variable {N : Type} [LinearOrder N] [Zero N] {P : ℕ → N → N → Prop} (B : RawModel P)
abbrev clearAt (d n : N) := program pr_squash B (B.pair d n)
def Safe (o b n : N) := n < B.S (B.S B.zero) ∨ n = B.S (B.S o) ∨ B.S (B.S b) < n
end

theorem readNorm (facts : Facts M) (d H i : M.N) :
    raw R (norm R d H) i = clearAt R d (raw R H i) := by
  have tr := transfer facts R (P:=fun B z =>
    let d := B.left z
    let H := B.left (B.right z)
    let i := B.right (B.right z)
    raw B (norm B d H) i = clearAt B d (raw B H i)) (by dsimp only; track_pr) (by
      intro z
      unfold raw norm clearAt
      action_std
      rw [(mapped ..).1,List.getElem?_map]
      generalize (tapes _).1[(_ : ℕ)]? = o; cases o <;> rfl) (R.pair d (R.pair H i))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

theorem strictly (facts : Facts M) {o b x y : M.N} (p : Safe R o b x) (q : Safe R o b y)
    (l : x < y) : clearAt R b x < clearAt R b y := by
  have tr := transfer facts R (P:=fun B z =>
    let o := B.left (B.left z)
    let b := B.right (B.left z)
    let x := B.left (B.right z)
    let y := B.right (B.right z)
    Safe B o b x → Safe B o b y → x < y → clearAt B b x < clearAt B b y)
    (by dsimp only; unfold Safe; track_pr) (by
      intro z
      unfold Safe clearAt
      action_std
      simp only [squash_eq]; omega) (R.pair (R.pair o b) (R.pair x y))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr p q l

variable {f} {s a i H J : M.N}

theorem addressNum (facts : Facts M) (a l : M.N) :
    program pr_number R (physicalAddr R a l) = add R (owner R a) l := by
  have tr := transfer facts R (P:=fun B z =>
    program pr_number B (B.pair (B.left (B.left z)) (add B (B.S (B.right (B.left z))) (B.right z))) =
      add B (owner B (B.left z)) (B.right z)) (by track_pr) (by
      intro z
      unfold owner add
      action_std
      rw [unpair (α:=Route) (β:=ℕ)]
      simp only [ofNat_nat,number,R5TRTrack.address,BTBMS.ColAddr.num,U]; omega) (R.pair a l)
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

theorem support (facts : Facts M) (cl : Closed f s a)
    (rank : i < count R a (trunk R (f.p.stateAt s) a)) (j : M.N) :
    let H := trunk R (f.p.stateAt s) a
    Safe R (owner R a) (add R (owner R a) (root R a H i)) (raw R (piece R a H i) j) := by
  intro H
  have lt (x : M.N) : x < R.S x := by rw [R.s]; exact R.M.lt_next _
  have step {x y} (k : x < y) : R.S x < R.S y := by
    rw [R.s]; exact R.M.lt_next_iff.mpr ((R.M.next _ _).mpr k)
  rcases view R (raw R (piece R a H i) j) with e|⟨k,e⟩
  · exact .inl (e.trans_lt ((lt _).trans (lt _)))
  rcases view R k with rfl|⟨n,rfl⟩
  · exact .inl (e.trans_lt (lt _))
  rw [e]
  exact .inr (((transferTest facts cl i j n).1 rank e).imp (congrArg (fun x => R.S (R.S x))) (fun l => step (step l)))

theorem beforeOfDiff (facts : Facts M) (j : M.N) (pre : ∀ u, u < j → raw R H u = raw R J u)
    (diff : raw R H j < raw R J j) : Before R H J := by
  rcases (laws R facts H J H).2.2 with h|rfl|h
  · exact h
  · exact (lt_irrefl _ diff).elim
  obtain ⟨k,p,l⟩ := R5TRNeighbors.discrepancy facts h
  rcases lt_trichotomy j k with w|rfl|w
  · exact (diff.ne' (p _ w)).elim
  · exact (diff.not_ge l.le).elim
  exact (l.ne' (pre _ w)).elim

theorem eqOfRaw (facts : Facts M) (h : ∀ j, raw R H j = raw R J j) : H = J := by
  rcases (laws R facts H J H).2.2 with l|e|l
  · obtain ⟨j,_,d⟩ := R5TRNeighbors.discrepancy facts l; exact (d.ne (h j)).elim
  · exact e
  obtain ⟨j,_,d⟩ := R5TRNeighbors.discrepancy facts l; exact (d.ne' (h j)).elim
end
end R5TRClosedKeys
