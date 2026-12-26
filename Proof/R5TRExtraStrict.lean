import R5TRExtraStrictBase
import R5TRExtraStartJoin
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000
namespace R5TRExtraStrict
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRFibres R5TRExtraStart
open Port.R5TRAssembly (Start Program)
open Port.R5TRCursor (program)
open Port.R5TRJoined (row)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {γ x y q tok : M.R} {n : ℕ} {s : Stage G} {u : Program.State a s}

theorem pairLt (tail : a.L = Core.R5TRLastWord.L f a.W facts)
    (pair : Core.R5TRNeighbors.OldPair f γ x y) (dx : (row a γ).has x) (dy : (row a γ).has y) :
    (row a γ).lt x y := by
  unfold row Port.R5TRAssembly.Start.cmp
  rw [tail]
  exact less facts a.writes pair dx.1.1 dy.1.1

/-- 普通段首项，对任意请求编码成立。 -/
theorem strict (tail : a.L = Core.R5TRLastWord.L f a.W facts) (q : M.R) : Strict a q :=
  fun _ _ _ _ _ p dx dy _ => pairLt tail p dx dy

/-- 原障碍的精确化，整个实写行坏，余下两种换标之一失败。 -/
theorem fault_iff (tail : a.L = Core.R5TRLastWord.L f a.W facts) :
    Fault n u q tok ↔ Bad G (bottom a q tok) ∧
      (¬ a.Exit q tok ∨ (0 < n ∧ ¬ Port.R5TRDictionary.Exit u (G.pair q tok))) := by
  unfold Fault
  apply or_iff_right
  rintro ⟨_,_,_,_,_,p,dx,dy,_,fail⟩
  exact fail (pairLt tail p dx dy)

variable (f : Frame path R) (facts : Facts M) (w : HasW G) (sch : RealClock.Scheme G)
local notation "A" => Start.actual f facts w sch

theorem oldCheck : OldCheck f facts w sch := fun _ _ _ q _ _ => strict (a:=A) rfl q

/-- 在同一条新实迹上用原请求、令牌读回，无须预设其余局部检查。 -/
theorem request {v : Program.State (Start.actual f facts w sch) s}
    (tr : (program A).Trace n s v) (hi : n < m-1)
    (r : ((A).rows n s).Request q) (t : G.edge (tokens (A).W (A).F) q tok) :
    Bad G (bottom A q tok) ∧
      (¬ (A).Exit q tok ∨ (0 < n ∧ ¬ Port.R5TRDictionary.Exit v (G.pair q tok))) :=
  (fault_iff (a:=A) rfl).mp (fault tr hi (ordinary f facts w sch) rfl rfl r t)
end
end R5TRExtraStrict
