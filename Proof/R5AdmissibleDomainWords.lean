import R5AdmissibleDomainHistory
import OneYTruth.PairPTO.KBCode

/-! Numerical words from the pinned `Scan.word`. The sole local evaluator
input is one genuine expansion on a nonempty standard source. -/
set_option autoImplicit false
namespace R5AdmissibleDomain.Words
open BTBMS BTBMS.Scan OneY.PairPTO.KB
open R4Forest.Histories (value)
open Primrec

abbrev W := List ℕ

def flat (w : List WordAtom) : W :=
  w.flatMap fun a => [(ofLex a).1,(ofLex (ofLex a).2).1,(ofLex (ofLex a).2).2]

def pack (x : Forest) := flat (word x)

theorem flat_lt (u v : List WordAtom) : flat u < flat v ↔ u < v := by
  induction u generalizing v with
  | nil => cases v <;> simp [flat]
  | cons a u ih =>
    cases v with
    | nil => simp [flat]
    | cons b v =>
      obtain ⟨i,j,k⟩ := a
      obtain ⟨r,s,t⟩ := b
      change i :: j :: k :: flat u < r :: s :: t :: flat v ↔
        toLex (i,toLex (j,k)) :: u < toLex (r,toLex (s,t)) :: v
      simp only [List.cons_lt_cons_iff,Prod.Lex.toLex_lt_toLex,ih,toLex_inj,Prod.mk.injEq]
      tauto

theorem pack_lt (x y : Forest) : pack x < pack y ↔ x < y :=
  (flat_lt _ _).trans (word_lt_iff x y)

private theorem branch_next (i n : ℕ) : wordCol i (branch i (n+1)) =
    wordCol i (branch i n) ++ [toLex (2*(i+n+1),toLex (1,i+n+1))] := by
  induction n generalizing i with
  | zero => simp [branch,wordCol,wordAt,wordCols,wordLater,Tree.empty]
  | succ n ih =>
    rw [branch.eq_2 i (n+1),branch.eq_2 i n]
    simp only [wordCol,wordAt,wordCols,wordLater,List.append_nil,List.cons_append,ih]
    rw [show i + 1 + n = i + (n + 1) by omega]

theorem seed_next (m : ℕ) : pack (seed (m+1)) = pack (seed m) ++ [2*m,1,m] := by
  cases m with
  | zero => rfl
  | succ n => simp [pack,word,seed,wordAt,wordCols,branch_next,flat]

theorem seed_pr : Primrec (fun m => pack (seed m)) := by
  let step := fun (_ : ℕ) (z : ℕ × W) => z.2 ++ [2*z.1,1,z.1]
  have ps : Primrec₂ step := .mk (list_append.comp (snd.comp snd)
    (list_cons.comp (nat_double.comp (fst.comp snd))
      (list_cons.comp (const 1) (list_cons.comp (fst.comp snd) (const [])))))
  refine (nat_rec' Primrec.id (const [0,0,0]) ps).of_eq ?_
  intro m
  suffices ∀ k, Nat.rec [0,0,0] (fun n a => step m (n,a)) k = pack (seed k) from this m
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    change Nat.rec [0,0,0] (fun n a => step m (n,a)) k ++ [2*k,1,k] = _
    rw [ih,seed_next]

/-- Shift letters and add a terminal zero to make a proper prefix smaller. -/
def terminated (x : W) := x.map Nat.succ ++ [0]

theorem terminated_lt (x y : W) : Before (terminated x) (terminated y) ↔ x < y := by
  induction x generalizing y with
  | nil => cases y <;> simp [terminated,Before]
  | cons i x ih =>
    cases y with
    | nil => simp [terminated,Before]
    | cons j y =>
      change Before ((i+1) :: terminated x) ((j+1) :: terminated y) ↔ _
      simp [Before,ih,List.cons_lt_cons_iff]

theorem lt_pr : PrimrecRel ((· < ·) : W → W → Prop) := by
  have e : Primrec terminated := list_append.comp
    (list_map Primrec.id (g := fun _ n => Nat.succ n) (.mk (succ.comp snd))) (const [0])
  exact (PrimrecRel.of_eq (r := fun x y => Before (terminated x) (terminated y))
    (primrec_Before.comp (e.comp fst) (e.comp snd)) terminated_lt)

/-- No behavior on ill-formed words is prescribed. The empty self-loop
is removed by the history evaluator, not by a hypothesis about the step. -/
structure Kernel where
  step : W → ℕ → W
  pr : Primrec₂ step
  exact_step : ∀ {x y : Forest} {n}, IsStd x → x ≠ Tree.empty →
    BTBMS.expand x n = some y → step (pack x) n = pack y

namespace Kernel
variable (k : Kernel)

def applyStep (s : Option W) (n : ℕ) : Option W :=
  s.bind fun x => if x = [] then none else some (k.step x n)

theorem applyStep_pr : Primrec₂ k.applyStep := by
  apply Primrec₂.mk
  exact option_bind (g := fun a x => if x = [] then none else some (k.step x a.2)) fst
    (.mk (Primrec.ite (Primrec.eq.comp snd (const [])) (const none)
      (option_some.comp (k.pr.comp snd (snd.comp fst)))))

theorem fail (ns : List ℕ) : ns.foldl k.applyStep none = none := by
  induction ns with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem run (ns : List ℕ) (x : Forest) (hx : IsStd x) :
    ns.foldl k.applyStep (some (pack x)) = (ns.foldlM paperOp x).map pack := by
  induction ns generalizing x with
  | nil => rfl
  | cons n ns ih =>
    rw [List.foldl_cons,List.foldlM_cons]
    by_cases e : x = Tree.empty
    · subst x; exact k.fail ns
    have ne : pack x ≠ [] := by
      intro h
      have eq : pack x = pack Tree.empty := h
      exact e (le_antisymm (not_lt.mp fun l => (pack_lt _ _).mpr l |>.ne eq.symm)
        (not_lt.mp fun l => (pack_lt _ _).mpr l |>.ne eq))
    have v := Closure.std_inL hx
    obtain ⟨y,h⟩ := Option.isSome_iff_exists.mp
      (Option.isSome_iff_ne_none.mpr (inL_expand_ne_none v n))
    rw [← expand_eq_paperOp e v.1 v.2.1 n,h,applyStep,Option.bind_some,if_neg ne,
      k.exact_step hx e h]
    exact ih y (.expand n hx h)

include k
theorem value_pr : Primrec (fun i => (value i).map pack) := by
  let runPair := fun a : ℕ × List ℕ => a.2.foldl k.applyStep (some (pack (seed a.1)))
  have pr : Primrec runPair := list_foldl (h := fun _ p => k.applyStep p.1 p.2)
    snd (option_some.comp (seed_pr.comp fst))
    (.mk (k.applyStep_pr.comp (fst.comp snd) (snd.comp snd)))
  refine (option_bind Primrec.decode (g := fun _ a => runPair a) (.mk (pr.comp snd))).of_eq ?_
  intro i
  unfold value
  cases h : (Encodable.decode i : Option (ℕ × List ℕ)) with
  | none => rfl
  | some a => exact k.run a.2 (seed a.1) (.seed a.1)

theorem weak_pr : PrimrecRel weak := by
  have valid := Primrec.eq.comp (option_isSome.comp k.value_pr) (const true)
  have read := option_getD.comp k.value_pr (const [])
  refine ((valid.comp (fst (β := ℕ))).and ((valid.comp snd).and
    (lt_pr.comp (read.comp snd) (read.comp fst)).not)).of_eq ?_
  rintro ⟨i,j⟩
  cases hi : value i <;> cases hj : value j <;>
    simp [weak,hi,hj,pack_lt]

theorem compile (m : ℕ) : Nonempty (Tests m) := tests_exist k.weak_pr m

end Kernel
end R5AdmissibleDomain.Words
