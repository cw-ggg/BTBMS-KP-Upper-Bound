import R5TranslateVerifiedPA

/-! 对内部程序号展开原算术模式，并逐项检查 plain 的递归。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5TranslateVerified
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5UpperChecker R5UpperKB.Machine
open R5UpperTranslation Encodable Denumerable
open Raw (PR PRPred Func)
open Nat.Partrec (Code)
noncomputable section
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
local notation "M" => RawModel.standardModel

def Program (k u : α) (c p : T) := k = T.eval R c u ∧ plainProg.val R k = T.eval R p u

def Binary (k u : α) := R.left u < k ∧ R.right u < k ∧
  (Program R k u (.join T.arg.fst T.arg.snd) (.join T.arg.fst.plain T.arg.snd.plain) ∨
   Program R k u (.compose T.arg.fst T.arg.snd) (.compose T.arg.fst.plain T.arg.snd.plain) ∨
   Program R k u (.recu T.arg.fst T.arg.snd) (.recu T.arg.fst.plain T.arg.snd.plain))

def PlainStep (k : α) :=
  (k < num R 4 ∧ plainProg.val R k = k) ∨
  ∃ u, u < k ∧ (Binary R k u ∨ Program R k u (.search .arg) (.lit 0))

def Plain (x : α) := ∀ k, k < R.S x → PlainStep R k

theorem pr_program {f g : Func} (a : PR f) (b : PR g) (c p : T) :
    PRPred (fun r z => Program r (f r z) (g r z) c p) :=
  (a.eq (c.pr.comp b)).and ((plainProg.pr.comp a).eq (p.pr.comp b))

theorem pr_plainStep : PRPred PlainStep := by
  have x := PR.id.left
  have y := PR.id.right
  have u := pr_program x y
  have b := (y.left.lt x).and ((y.right.lt x).and
    ((u (.join T.arg.fst T.arg.snd) (.join T.arg.fst.plain T.arg.snd.plain)).or
    ((u (.compose T.arg.fst T.arg.snd) (.compose T.arg.fst.plain T.arg.snd.plain)).or
    (u (.recu T.arg.fst T.arg.snd) (.recu T.arg.fst.plain T.arg.snd.plain)))))
  have t := (b.or (u (.search .arg) (.lit 0))).exBound PR.id
  refine (((PR.id.lt (pr_num 4)).and (plainProg.pr.eq PR.id)).or t).of_iff ?_
  intro N l z W r i
  simp only [PlainStep,Binary,r.left_pair,r.right_pair]

theorem pr_plain : PRPred Plain := by
  refine ((pr_plainStep.pre PR.id.right).allBound PR.id.succ).of_iff ?_
  intro N l z W r i
  simp only [Plain,r.right_pair]

theorem plain_code (c : Code) : plainProg.val M (encode c) = encode (RawSyntax.plain c) := by
  rw [Prog.std,ofNat_encode]; rfl

theorem plain_step_std (c : Code) : PlainStep M (encode c) := by
  cases c with
  | zero | succ | left | right => left; rw [plain_code]; exact ⟨by decide,rfl⟩
  | rfind' a =>
    right; refine ⟨encode a,?_,.inr ?_⟩
    · rw [Code.encodeCode_eq,Code.encodeCode]; omega
    simp only [Program,T.search,T.plus4,T.eval,T.succ_std,twice_std,plain_code,num_std]
    exact ⟨rfl,rfl⟩
  | pair a b | comp a b | prec a b =>
    have e : Nat.pair (encode a) (encode b) < encode (Code.pair a b) ∧
        Nat.pair (encode a) (encode b) < encode (Code.comp a b) ∧
        Nat.pair (encode a) (encode b) < encode (Code.prec a b) := by
      simp only [Code.encodeCode_eq,Code.encodeCode]; omega
    right; refine ⟨Nat.pair (encode a) (encode b),?_,.inl ⟨?_,?_,?_⟩⟩
    · first | exact e.1 | exact e.2.1 | exact e.2.2
    · rw [proj₁,tag,Nat.unpair_pair]; apply (Nat.left_le_pair _ (encode b)).trans_lt
      first | exact e.1 | exact e.2.1 | exact e.2.2
    · rw [proj₂,val,Nat.unpair_pair]; apply (Nat.right_le_pair (encode a) _).trans_lt
      first | exact e.1 | exact e.2.1 | exact e.2.2
    simp only [Program,T.join,T.compose,T.recu,T.plus4,T.eval,T.succ_std,T.pair_std,twice_std,
      proj₁,proj₂,tag,val,Nat.unpair_pair,plain_code]
    first | exact .inl ⟨rfl,rfl⟩ | exact .inr (.inl ⟨rfl,rfl⟩) | exact .inr (.inr ⟨rfl,rfl⟩)

theorem plain_std (x : ℕ) : Plain M x := fun k _ => encode_ofNat (α:=Code) k ▸ plain_step_std (ofNat Code k)

end
end R5TranslateVerified
