import R5UpperKernelWrite
import R5KProgramWalk

/-! Default FS at the requested index. Only the history evaluator rejects
continuation from the empty forest. -/
set_option autoImplicit false
namespace R5UpperKernel
open BTBMS BTBMS.Scan R4Validity R5WCode TBMSY.BTBMS.NER
open R5AdmissibleDomain R5AdmissibleDomain.Words
open Primrec (fst snd const)

def nextWord (w : W) (n : ℕ) : Option W := (Raw.fs (decode w) n).map write

theorem pr_nextWord : Primrec₂ nextWord := .mk (Primrec.option_map
  (R5KProgram.pr_fs.comp (pr_decode.comp fst) snd) (.mk (pr_write.comp snd)))

theorem nextWord_pack {x : Forest} (h : InL x) (n : ℕ) :
    nextWord (pack x) n = (BTBMS.expand x n).map pack := by
  rw [nextWord,decode_pack,fs_eq h]
  cases BTBMS.expand x n <;> simp [write_enc]

def step (w : W) (n : ℕ) := (nextWord w n).getD []

theorem pr_step : Primrec₂ step :=
  .mk (Primrec.option_getD.comp (pr_nextWord.comp fst snd) (const []))

theorem step_pack {x y : Forest} {n : ℕ} (h : InL x) (e : BTBMS.expand x n = some y) :
    step (pack x) n = pack y := by rw [step,nextWord_pack h,e]; rfl

def kernel : Kernel where
  step := step
  pr := pr_step
  exact_step hx _ e := step_pack (Closure.std_inL hx) e

theorem step_seed (m n : ℕ) :
    nextWord (pack (seed m)) n = (BTBMS.expand (seed m) n).map pack :=
  nextWord_pack (Closure.std_inL (.seed m)) n

theorem run_seed (m : ℕ) (ns : List ℕ) :
    ns.foldl kernel.applyStep (some (pack (seed m))) = (ns.foldlM paperOp (seed m)).map pack :=
  kernel.run ns _ (.seed m)

theorem value_pr : Primrec (fun i => (R4Forest.Histories.value i).map pack) := kernel.value_pr

theorem weak_pr : PrimrecRel weak := kernel.weak_pr

end R5UpperKernel
