import R5TRDictionaryOld
import R5TRCursorProgram
set_option autoImplicit false
namespace R5TRDictionary
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame R5TRReadback
open R5TRAssembly R5TRHigher R5TRHigher.Join R5TRCursor
noncomputable section
variable {M : Model} {G : Ground M} {c : M.R} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}

theorem decodeRaise (a : Start f facts) (n : ℕ) (z : c ≠ stop G) :
    decode a (n+1) (liftLetter G c) = decode a n c := by
  rw [decode,decode,liftLetter,if_neg z,right,(R5TRBooks.sides G _ _).2,oldTag]
end
end R5TRDictionary
