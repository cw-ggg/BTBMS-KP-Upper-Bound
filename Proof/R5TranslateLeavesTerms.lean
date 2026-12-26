import R5TranslateLeavesTransfer

/-! 用同一个内部模型的投影、后继与配对写出带参数的原码。 -/
set_option autoImplicit false
namespace R5TranslateLeaves
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5UpperTranslation R5UpperKB.Machine
open Raw (Func Pred PR PRPred)
open Nat.Partrec (Code)
noncomputable section
local notation "M" => RawModel.standardModel

structure T where
  get : Func
  pr : PR get

structure B where
  holds : Pred
  pr : PRPred holds

namespace T

def id : T := ⟨fun _ x => x,PR.id⟩
def lit (n : ℕ) : T := ⟨fun r _ => num r n,pr_num _⟩
def pair (a b : T) : T := ⟨fun r z => r.pair (a.get r z) (b.get r z),a.pr.pair b.pr⟩
def l (a : T) : T := ⟨fun r z => r.left (a.get r z),a.pr.left⟩
def r (a : T) : T := ⟨fun m z => m.right (a.get m z),a.pr.right⟩
def s (a : T) : T := ⟨fun m z => m.S (a.get m z),a.pr.succ⟩
def use {f : ℕ → ℕ} (p : Prog f) (a : T) : T := ⟨fun r z => p.val r (a.get r z),p.pr.comp a.pr⟩
def app {P : ℕ → Prop} (p : Test P) (a : T) : B := ⟨fun r z => Run r p (a.get r z),pr_run p a.pr⟩
def eq (a b : T) : B := ⟨fun r z => a.get r z = b.get r z,a.pr.eq b.pr⟩
def lt (a b : T) : B := ⟨fun r z => a.get r z < b.get r z,a.pr.lt b.pr⟩
end T
namespace B

def and (a b : B) : B := ⟨fun r z => a.holds r z ∧ b.holds r z,a.pr.and b.pr⟩
def or (a b : B) : B := ⟨fun r z => a.holds r z ∨ b.holds r z,a.pr.or b.pr⟩
def imp (a b : B) : B := ⟨fun r z => a.holds r z → b.holds r z,a.pr.imp b.pr⟩
def iff (a b : B) : B := ⟨fun r z => a.holds r z ↔ b.holds r z,a.pr.iff b.pr⟩
def neg (a : B) : B := ⟨fun r z => ¬a.holds r z,a.pr.neg⟩
end B

open T

def twice (a : T) : T :=
  ⟨fun R z => (PA.numbers R.toRaw).plus (a.get R z) (a.get R z),
    ⟨Code.comp PA.add (a.pr.pair a.pr).choose,⟨PA.add_pr,(a.pr.pair a.pr).choose_spec.1⟩,fun R z =>
      (R.comp_eval ((a.pr.pair a.pr).choose_spec.2 R z)).mpr
        ((PA.numbers R.toRaw).add_eval _ _)⟩⟩

theorem twice_std (a : T) (z : ℕ) : (twice a).get M z = 2 * a.get M z := by
  rw [two_mul]; exact PA.standard_add _ _

def pairC (a b : T) := (twice (twice (a.pair b))).s.s.s.s
def compC (a b : T) := (twice (twice (a.pair b)).s).s.s.s.s
def precC (a b : T) := (pairC a b).s
def searchC (a : T) := (twice (twice a).s).s.s.s.s.s
def idx (a : T) := compC (lit (indexOf Raw.equalCode)) (pairC (compC a (lit 2)) (lit 3))
def plainP : Prog (fun e => indexOf (RawSyntax.plain (Denumerable.ofNat Code e))) :=
  build (indexOf_pr.comp (RawSyntax.plain_pr.comp (Primrec.ofNat Code)))
def plain (a : T) := use plainP a

def text (e : ℕ) := Denumerable.ofNat Code e

theorem index_text (e : ℕ) : indexOf (text e) = e := Denumerable.encode_ofNat _

theorem text_index (c : Code) : text (indexOf c) = c := Denumerable.ofNat_encode _

theorem pair_std (a b : T) (z : ℕ) : (pairC a b).get M z =
    indexOf (.pair (text (a.get M z)) (text (b.get M z))) := by
  simp only [pairC,T.s,twice_std]
  unfold indexOf; rw [Code.encodeCode_eq,Code.encodeCode.eq_5,← Code.encodeCode_eq]
  simp only [text,Denumerable.encode_ofNat]; rfl

theorem comp_std (a b : T) (z : ℕ) : (compC a b).get M z =
    indexOf (.comp (text (a.get M z)) (text (b.get M z))) := by
  simp only [compC,T.s,twice_std]
  unfold indexOf; rw [Code.encodeCode_eq,Code.encodeCode.eq_6,← Code.encodeCode_eq]
  simp only [text,Denumerable.encode_ofNat]; rfl

theorem prec_std (a b : T) (z : ℕ) : (precC a b).get M z =
    indexOf (.prec (text (a.get M z)) (text (b.get M z))) := by
  simp only [precC,T.s,pairC,twice_std]
  unfold indexOf; rw [Code.encodeCode_eq,Code.encodeCode.eq_7,← Code.encodeCode_eq]
  simp only [text,Denumerable.encode_ofNat]; rfl

theorem search_std (a : T) (z : ℕ) : (searchC a).get M z =
    indexOf (.rfind' (text (a.get M z))) := by
  simp only [searchC,T.s,twice_std]
  unfold indexOf; rw [Code.encodeCode_eq,Code.encodeCode.eq_8,← Code.encodeCode_eq]
  simp only [text,Denumerable.encode_ofNat]; rfl

theorem idx_std (a : T) (z : ℕ) : (idx a).get M z = Raw.runIndex (text (a.get M z)) := by
  have l : text 2 = Code.left := text_index .left
  have r : text 3 = Code.right := text_index .right
  simp only [idx,comp_std,pair_std,T.lit,num_std,text_index,l,r]
  rfl

theorem plain_std (a : T) (z : ℕ) : (plain a).get M z =
    indexOf (RawSyntax.plain (text (a.get M z))) := plainP.std _
end
end R5TranslateLeaves
