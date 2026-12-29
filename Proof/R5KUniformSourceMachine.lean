import R5KUniformSourceHost
import R5KUniformSourceSound

/-! 标签存放证明、源程序与位化后的程序号。域只做本原递归的句法检验。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace R5KUniformSource
open Nat.Partrec (Code)
open OneY.PairPTO OneY.PairPTO.ACA Second Calibration OmegaY.PTO.Gap R5KFullRoute
open R5KSeedSource (lex tag)
open Syntax Derivation Ordinal
open scoped Classical R5UpperChecker

def input (a : ℕ) := Denumerable.ofNat Code a.unpair.1.unpair.2
abbrev originalCode (a : ℕ) := RawSyntax.plain (input a)
abbrev ticket (a : ℕ) := a.unpair.1.unpair.1

def test (a : ℕ) := a.unpair.2 = indexOf (Raw.bit (originalCode a)) ∧
    accepts (ticket a) (lastWO (originalCode a))

theorem testP : PrimrecPred test := by
  have d : Primrec input := (Primrec.ofNat Code).comp
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
  have b : Primrec Raw.bit := Code.primrec₂_comp.comp (Primrec.const _)
    (Code.primrec₂_pair.comp (Primrec.const _) Primrec.id)
  exact (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair)
    (indexOf_pr.comp (b.comp (RawSyntax.plain_pr.comp d)))).and
    (pr_accepts.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
      (lastP.comp d))

theorem valid : Legit test := by
  intro a h
  have p : RawProof (originalCode a) := (accepts_iff _).mp ⟨_,h.2⟩
  have k := RawSyntax.noSearch (input a)
  exact ⟨block _ k p,h.1.symm,(R5KOmegaOneRule.sameWO _).mpr (toBit k p)⟩

def stamp (n : ℕ) (c : Code) := tag (Nat.pair n (indexOf c)) (Raw.bit c)

theorem stamp_test (n : ℕ) (c : Code) (k : NoSearch c) :
    test (stamp n c) ↔ accepts n (lastWO c) := by
  simp [test,stamp,tag,originalCode,ticket,input,indexOf,RawSyntax.plain_eq c k]

theorem covers : Covers test := by
  intro T k p
  obtain ⟨n,a⟩ := (original _).mpr p
  have b : RawProof T.index := (R5KOmegaOneRule.sameWO _).mp p
  exact ⟨block _ k b,Nat.pair n (indexOf T.index),standard_order T,
    (stamp_test n _ k).mpr a⟩

theorem rowsP : PrimrecPred (Live test) := testP.comp (Primrec.fst.comp Primrec.unpair)

theorem domain : ∃ d : Code, NoSearch d ∧ ∀ i j, standard (indexOf d) i j ↔ Live test i := by
  obtain ⟨d,k,h⟩ := compile_test (rowsP.comp (Primrec.fst.comp Primrec.unpair))
  refine ⟨d,k,fun i j => ?_⟩
  rw [Raw.standardModel.test]
  change 1 ∈ d.eval (Nat.pair i j) ↔ _
  rw [h,Nat.unpair_pair,Part.mem_some_iff]
  by_cases e : Live test i <;> simp [e]

def code := domain.choose
abbrev dom := some (indexOf code)

theorem exact_row : Descent.inside standard dom = Live test := by
  funext i; exact propext (domain.choose_spec.2 i i)

def host : Declared.Order := by
  have w : IsWellOrder {i // Descent.inside standard dom i}
      (fun x y => standard lex x.val y.val) := by rw [exact_row]; exact wellOrder valid
  have d : ComputablePred (Descent.inside standard dom) := by
    rw [exact_row]; exact rowsP.computablePred
  exact ⟨dom,lex,d,edges d w,w⟩

theorem link : Link test host := ⟨rfl,fun i => iff_of_eq (congrFun exact_row i)⟩

theorem height : host.otp = κ := (link.total valid covers).1

theorem proper (x : Row host) : ∃ Q, Slice host Q ∧ Q.otp = @typein _ (Prior host) host.wo x ∧
    ∀ i, inside Q i ↔ inside host i ∧ standard host.rel i x.val := link.row valid x
end R5KUniformSource
