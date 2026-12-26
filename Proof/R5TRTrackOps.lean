import R5TRTrackRegister
set_option autoImplicit false
namespace R5TRTrack
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open Primrec (fst snd const)
open TBMSY.BTBMS.NER.Raw (Focus locate above run splice loop replace retain insertHigh raised)
open scoped R5KProgram
open R5KProgram (pr_run pr_splice pr_loop pr_insert pr_replace pr_retain)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

abbrev Fields := ℕ × ℕ × Column × ℕ

def focus (p : Fields) : Focus := ⟨p.1,p.2.1,p.2.2.1,p.2.2.2,false⟩

theorem pr_focus : Primrec focus := R5KProgram.pr_focus fst (fst.comp snd) (fst.comp (snd.comp snd))
  (snd.comp (snd.comp snd)) (const false)

theorem pr_splice0 : Primrec (fun z : ℕ × Expr × Fields × ℕ =>
    splice z.1 z.2.1 (focus z.2.2.1) z.2.2.2) := pr_splice.comp (fst.pair ((fst.comp snd).pair
      ((pr_focus.comp (fst.comp (snd.comp snd))).pair (snd.comp (snd.comp snd)))))

theorem pr_loop0 : Primrec (fun z : Fields × Expr × List Entry × ℕ × ℕ =>
    loop (focus z.1) z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := pr_loop.comp
  (((pr_focus.comp fst).pair ((fst.comp snd).pair (fst.comp (snd.comp snd)))).pair
    (snd.comp (snd.comp snd)))

theorem pr_where : Primrec (fun z : ℕ × Expr => locate z.1 z.2) := R5KProgram.pr_locate.comp fst snd

theorem pr_position : Primrec (fun z : ℕ × Expr => z.1 + z.2.columns.length + 1) :=
  Primrec.succ.comp (Primrec.nat_add.comp fst (Primrec.list_length.comp (pr_columns.comp snd)))

theorem pr_trunc : Primrec TBMSY.BTBMS.NER.Raw.dropLast :=
  (fst.comp pr_splitE).of_eq (by intro x; cases x <;> rfl)

def copies (c : Column) (v : ℕ) (h : Expr) (n : ℕ) := TBMS.Floor.refine c v (List.replicate n h)

theorem pr_copies : Primrec (fun z : Column × ℕ × Expr × ℕ => copies z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  have rep : Primrec₂ (List.replicate (α := Expr)) := by
    apply Primrec₂.mk
    refine (Primrec.nat_rec' (h := fun a b => a.2 :: b.2) fst (const [])
      (.mk (Primrec.list_cons.comp (snd.comp fst) (snd.comp snd)))).of_eq ?_
    rintro ⟨n,x⟩
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ]; exact congrArg (List.cons x) ih
  exact Primrec.list_foldl (h := fun a b => Column.snoc b.1 a.2.1 b.2)
    (rep.comp (snd.comp (snd.comp snd)) (fst.comp (snd.comp snd))) fst
    (.mk (pr_csnoc.comp (fst.comp snd) ((fst.comp (snd.comp fst)).pair (snd.comp snd))))

theorem copies_next (c : Column) (v : ℕ) (h : Expr) (n : ℕ) :
    copies c v h (n+1) = (copies c v h n).snoc v h := by
  unfold copies TBMS.Floor.refine
  rw [List.replicate_succ',List.foldl_append]; rfl

theorem expr_snoc (x c : ℕ) : ofNat Expr (Nat.pair x c).succ =
    (ofNat Expr x).snoc (ofNat Column c) := by
  rw [←ofNat_encode ((ofNat Expr x).snoc (ofNat Column c))]
  change _ = ofNat Expr (Nat.pair (encode (ofNat Expr x)) (encode (ofNat Column c))).succ
  rw [encode_ofNat,encode_ofNat]

theorem col_snoc (c v h : ℕ) : ofNat Column (Nat.pair c (Nat.pair v h)).succ =
    (ofNat Column c).snoc v (ofNat Expr h) := by
  rw [←ofNat_encode ((ofNat Column c).snoc v (ofNat Expr h))]
  change _ = ofNat Column (Nat.pair (encode (ofNat Column c)) (Nat.pair v (encode (ofNat Expr h)))).succ
  rw [encode_ofNat,encode_ofNat]

theorem expr_code (x : Expr) (c : Column) : encode (x.snoc c) =
    (Nat.pair (encode x) (encode c)).succ := rfl

theorem col_code (c : Column) (v : ℕ) (h : Expr) : encode (c.snoc v h) =
    (Nat.pair (encode c) (Nat.pair v (encode h))).succ := rfl

theorem mark_code (r t : ℕ) (c : Column) (l : ℕ) (s : Bool) :
    encode (Focus.mk r t c l s) = Nat.pair r (Nat.pair t (Nat.pair (encode c)
      (Nat.pair l (encode s)))) := rfl

theorem mark_eq (r t c l : ℕ) (s : Bool) (o : Option Focus) :
    encode o = (Nat.pair r (Nat.pair t (Nat.pair c (Nat.pair l (encode s))))).succ ↔
    o = some (Focus.mk r t (ofNat Column c) l s) := by
  rw [←encode_injective.eq_iff (a := o) (b := some _),encode_some,mark_code,encode_ofNat]

theorem none_iff {α : Type} [Encodable α] (o : Option α) : encode o = 0 ↔ o = none :=
  encode_injective.eq_iff (a := o) (b := none)

theorem expr_nil (x : ℕ) : x = 0 ↔ ofNat Expr x = .nil := by
  constructor
  · rintro rfl; exact expr_zero
  · intro h; rw [←encode_ofNat (α := Expr) x,h]; rfl

theorem col_nil (x : ℕ) : x = 0 ↔ ofNat Column x = .nil := by
  constructor
  · rintro rfl; exact col_zero
  · intro h; rw [←encode_ofNat (α := Column) x,h]; rfl

macro "action_std" : tactic => `(tactic| simp only [program_std,pair_std,prod_std,zero_std,
  succ_std,num_std,ofNat_encode,ofNat_nat,encode_ofNat,expr_zero,col_zero,list_zero,
  expr_snoc,col_snoc,encode_nat,mark_eq,none_iff])

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

abbrev sn (x y : N) := R.S (R.pair x y)
abbrev cs (c v h : N) := sn R c (R.pair v h)
abbrev marked (r t c l : N) (s : Bool) := sn R r (R.pair t (R.pair c (R.pair l (num R.toRaw (encode s)))))
abbrev exec (k b n : N) := program (pr_run pr_splice) R (R.pair (R.pair k b) n)
abbrev pos (k b : N) := program pr_position R (R.pair k b)
abbrev mark (k b : N) := program pr_where R (R.pair k b)
abbrev fields (r t c l : N) := R.pair r (R.pair t (R.pair c l))
abbrev joinAt (k x r t c l n : N) := program pr_splice0 R
  (R.pair k (R.pair x (R.pair (fields R r t c l) n)))
abbrev repeatAt (c v h n : N) := program pr_copies R (R.pair c (R.pair v (R.pair h n)))
end

variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)

theorem exactMove (facts : Facts M) (x n y : M.N) :
    M.pred (indexOf moveCode) (R.pair x n) y ↔ x ≠ R.zero ∧ exec R R.zero x n = R.S y := by
  let i := Raw.PR.id.left.left
  let j := Raw.PR.id.left.right
  let z := Raw.PR.id.right
  have law := ((i.pair j).rel z moveTest.1).iff ((i.eq Raw.PR.zero).neg.and
    (((program_pr (pr_run pr_splice)).comp ((Raw.PR.zero.pair i).pair j)).eq z.succ))
  have t := transfer facts R law (by
    intro u
    simp only [moveTest.exact]
    action_std
    simp only [R5UpperSeeds.move,Nat.unpair_pair,some_iff,expr_nil]
    rfl) (R.pair (R.pair x n) y)
  simp only [R.left_pair,R.right_pair] at t
  exact t
end
end R5TRTrack
