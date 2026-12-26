import R5TranslateEndShape

/-! 固定外部树的每个构造子在内部数域上求值。关系号可非标准。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TranslateEnd
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy.ThreeSort.Arithmetic
open R5UpperTranslation
open Raw (PR PRPred Func)
noncomputable section
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
local notation "M" => RawModel.standardModel

noncomputable def encode (u : ℕ → α) : Formula → α
  | .eq i j => R.pair (num R 0) (R.pair (num R i) (num R j))
  | .rel k i j => R.pair (num R 1) (R.pair (u k) (R.pair (num R i) (num R j)))
  | .mem i j => R.pair (num R 2) (R.pair (num R i) (num R j))
  | .neg p => neg R (encode u p)
  | .and p q => R.pair (num R 4) (R.pair (encode u p) (encode u q))
  | .ex i p => ex R 5 (num R i) (encode u p)
  | .exSet i p => ex R 6 (num R i) (encode u p)

theorem encode_std (u : ℕ → ℕ) (p : Formula) :
    encode M u p = formulaCode (subst u p) := by
  induction p <;> simp only [encode,neg,ex,formulaCode,subst,num_std, *] <;> rfl

theorem pr_encode (u : ℕ → Func) (a : ∀ k, PR (u k)) (p : Formula) :
    PR (fun r x => encode r (fun k => u k r x) p) := by
  induction p with
  | eq i j => exact (pr_num 0).pair ((pr_num i).pair (pr_num j))
  | rel k i j => exact (pr_num 1).pair ((a k).pair ((pr_num i).pair (pr_num j)))
  | mem i j => exact (pr_num 2).pair ((pr_num i).pair (pr_num j))
  | neg _ ih => exact pr_neg ih
  | and _ _ ih jh => exact (pr_num 4).pair (ih.pair jh)
  | ex i _ ih => exact pr_ex 5 (pr_num i) ih
  | exSet i _ ih => exact pr_ex 6 (pr_num i) ih

def mark (e : α) := R.S (R.S (R.S (R.S (R.S e))))

def env (d e : α) (k : ℕ) := if k < 5 then num R k else mark R
  (symbols d e (num R Raw.fstIndex) (num R Raw.sndIndex) (num R Raw.succIndex) (k-5))

def source (b : Bool) (d e : α) := encode R (env R d e) (liftFormula (template b))

theorem env_std (d e : ℕ) : env M d e =
    tagged (symbols d e Raw.fstIndex Raw.sndIndex Raw.succIndex) := by
  funext k
  have a (n : ℕ) : mark M n = 5+n := (Nat.add_comm n 5)
  simp only [env,tagged,num_std,a]

theorem source_std (b : Bool) (d e : ℕ) :
    source M b d e = formulaCode (R5AdmissibleRoot.NoPath (dom b d) e) := by
  rw [source,env_std,encode_std,actual_lift]

theorem pr_env {d e : Func} (a : PR d) (c : PR e) (k : ℕ) :
    PR (fun r x => env r (d r x) (e r x) k) := by
  unfold env
  by_cases h : k < 5
  · simp only [if_pos h]; exact pr_num k
  simp only [if_neg h]
  suffices p : PR (fun r x => symbols (d r x) (e r x) (num r Raw.fstIndex)
      (num r Raw.sndIndex) (num r Raw.succIndex) (k-5)) from p.succ.succ.succ.succ.succ
  match k-5 with
  | 0 => exact a
  | 1 => exact c
  | 2 => exact pr_num Raw.fstIndex
  | 3 => exact pr_num Raw.sndIndex
  | _+4 => exact pr_num Raw.succIndex

theorem pr_source {d e : Func} (b : Bool) (a : PR d) (c : PR e) :
    PR (fun r x => source r b (d r x) (e r x)) :=
  pr_encode (fun k => fun r x => env r (d r x) (e r x) k) (pr_env a c) (liftFormula (template b))

theorem source_imp (b : Bool) (d e : α) : ∃ g t, source R b d e = imp R g t := by
  unfold source liftFormula GapStudy.ThreeSort.Tagged.statement Formula.imp
  simp only [encode]
  exact ⟨_,_,rfl⟩

end
end R5TranslateEnd
