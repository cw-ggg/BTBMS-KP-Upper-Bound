import R5TRBooksSeed
import R5TRHigher
import R5TRSplitReturn
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 3000
namespace R5TRNest
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRRegistration
open Primrec (fst snd const)
open R4Validity (enc)
open TBMS.Native (Expr)
noncomputable section

def answer (x : Expr) (a : Addr) : Option ℕ :=
  ((column x a).bind fun c => (cut c).head?).map Prod.fst

theorem pr_answer : Primrec (fun z : Expr × Addr => answer z.1 z.2) :=
  Primrec.option_map (Primrec.option_bind pr_column (.mk (pr_first.comp (pr_cut.comp snd))))
    (.mk (fst.comp snd))

open BTBMS BTBMS.Scan

def key (a : ℕ) (H : Forest) : WithTop Key := relKey a H
def bare : List (WithTop Key) := [key 0 Tree.empty]

theorem key_nil (a : ℕ) : key a Tree.empty = key 0 Tree.empty := by
  unfold key; rw [relKey_eq_empty.mpr rfl,relKey_eq_empty.mpr rfl]

theorem key_pos {H : Forest} (e : H ≠ Tree.empty) (a : ℕ) : key 0 Tree.empty < key a H :=
  WithTop.coe_lt_coe.mpr (Closure.relKey_empty_lt (Forest.empty_lt e))

theorem cursor_bare (a : ℕ) (l : BTBMS.Column) :
    Scan.cursor (l.map (fun x => key a x.2)) bare = skip (R4Validity.col l) := by
  cases l with
  | nil => simp [bare,Scan.cursor,skip,R4Validity.entries]
  | cons t l =>
    obtain ⟨p,H⟩ := t
    have eq : enc H = Expr.nil ↔ H = Tree.empty := by
      rw [←R4Validity.enc_empty,R4Validity.enc_injective.eq_iff]
    simp only [skip,R4Validity.entries,List.map_cons,List.head?_cons,Option.map_some,
      R4Validity.cell,Option.some.injEq,eq,bare]
    by_cases h : H = Tree.empty
    · rw [if_pos h,h,key_nil,Scan.cursor,if_neg (lt_irrefl _),if_pos rfl,cursor_nil_right]
    have t := key_pos h a
    rw [if_neg h,Scan.cursor,if_neg t.not_gt,if_neg t.ne',cursor_nil_right]

theorem answer_eq (E : Forest) (a : Addr) :
    answer (enc E) a = (resp E (actualKeys E) (address a) bare).map Nat.succ := by
  unfold answer resp actualKeys
  rw [column_enc]
  cases E.colAt (address a) with
  | none => rfl
  | some l =>
    simp only [Option.map_some,Option.bind_some,Option.getD_some,cut_drop,List.head?_drop,
      R4Validity.entries,List.getElem?_map]
    have c := cursor_bare (number a) l
    unfold key number at c
    rw [c]
    cases l[skip (R4Validity.col l)]? <;> rfl

theorem smaller (a : ℕ) {l : BTBMS.Column} {i : ℕ} (hi : i < l.length) :
    bare ≤ cutQuery (l.map (fun x => key a x.2)) (i+1) := by
  refine le_trans ?_ (cutQuery_mono _ (show 1 ≤ i+1 by omega))
  cases l with
  | nil => exact (Nat.not_lt_zero _ hi).elim
  | cons x l =>
    change [key 0 Tree.empty] ≤ [key a x.2]
    by_cases e : x.2 = Tree.empty
    · rw [e,key_nil a]
    exact le_of_lt (List.Lex.rel (key_pos e a))

/-- The preceding slot is active on this very stack. The genuine normalized
query of condition A is reduced to the one-empty-key query. -/
theorem adjacent {E : Forest} (v : InL E) {c : ColAddr} {l : BTBMS.Column}
    (h : E.colAt c = some l) {j p q : ℕ} {H K : Forest}
    (r : l[j]? = some (p,H)) (s : l[j+1]? = some (q,K)) :
    Scan.Path E (actualKeys E) c bare p q := by
  have u := v.2.2.2.1 c ((Tree.mem_colAddrs_iff _ _).mpr (by rw [h]; rfl)) (j+1) q
    (by simp [parents,h,s])
  simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,parents,h,Option.getD_some,
    List.getElem?_map,r,Option.map_some] at u
  refine Closure.path_nesting_path v.1 v.2.2.2.1 c (by simp [bare,Noninc]) (cutQuery_noninc _ _) ?_ u
  simp only [actualKeys,h,Option.getD_some]
  exact smaller _ (List.getElem?_eq_some_iff.mp r).choose

end
end R5TRNest
