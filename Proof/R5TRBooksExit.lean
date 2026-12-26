import R5TRBooksSheet
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRBooks
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback
noncomputable section
open R5TRPropagate R5WCode R5TRFibres
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {G : Ground M} (W : Window G) (F : M.F)
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} (f : Frame path R) (facts : Facts M) {X : Type} {Γ : Ctx M X}
variable {W F f} {L H : M.F} {P : Axis M} {s q tok : M.R}
local notation "C" => compare W f L

/-- A new label attained on the old whole chosen stream. -/
def Hit (f : Frame path R) (s u b : M.R) := ∃ i, Tag f (G.col u i) (pos f s (G.col u i)) b

def Smallest (W : Window G) (f : Frame path R) (s u b : M.R) := Hit f s u b ∧
    ∀ d, (names W).has d → (names W).lt d b → ¬Hit f s u d

/-- At most one price comparison per equality step. It can occur anywhere
on the least attained lower fibre, even much later than the first exit. -/
def One (W : Window G) (F : M.F) (f : Frame path R) (L H : M.F) (P : Axis M) (α : M.R) :=
  ∀ k u b v, let s := event G k true
             let t := event G (R.S k) false
             Chosen G P (Row W F f (compare W f L) H s (stamp G α)) u →
             Smallest W f t u b → (names W).lt b (stamp G α) →
             Chosen G P (Row W F f (compare W f L) H t b) v →
             ∃ i j, let x := G.col u i
                    let y := G.col v j
                    Tag f x (pos f t x) b ∧ P.lt x y ∧ Lex W f L (x,pos f t x) (y,pos f t y)

open OneY.PairPTO OneY.PairPTO.Calibration Encodable Denumerable
open GapStudy.ThreeSort.Arithmetic OmegaY.PTO.Sentence

include facts in
theorem addSucc (R : RawModel M.pred) (i j : M.N) :
    R5TRTrack.add R i (R.S j) = R.S (R5TRTrack.add R i j) := by
  have v := transfer facts R (P:=fun B z =>
    R5TRTrack.add B (B.left z) (B.S (B.right z)) = B.S (R5TRTrack.add B (B.left z) (B.right z)))
    (by unfold R5TRTrack.add; track_pr) (by
      intro z
      unfold R5TRTrack.add
      action_std
      exact Nat.add_succ _ _) (R.pair i j)
  simp only [R.left_pair,R.right_pair] at v
  exact v

/- This is a real in the model even for a nonstandard start i. -/
include facts f in
theorem tail (u : M.R) (i : M.N) : ∃ v, G.col v G.zero = G.col u i ∧
    ∀ j, ∃ k, G.col v j = G.col u k ∧ G.col v (G.succ j) = G.col u (G.succ k) := by
  obtain ⟨v,h⟩ := G.of_bits (P:=fun j k => M.lower k (G.col u (R5TRTrack.add R i j)))
    (fun a b => (num b).mem (G.col_def (Real.const _) (addLow f (Local.Num.const _) (num a))))
  have e (j) : G.col v j = G.col u (R5TRTrack.add R i j) := M.real_ext (h _)
  refine ⟨v,?_,fun j => ⟨_,e j,?_⟩⟩
  · rw [e,Ground.zero,f.p.zero,(sumLaw facts R i i).1]
  rw [e,Ground.succ,f.p.succ,addSucc facts]

include facts in
theorem badTail {u b : M.R} 
    (step : ∀ i, Tag f (G.col u i) (pos f s (G.col u i)) b →
      Tag f (G.col u (G.succ i)) (pos f s (G.col u (G.succ i))) b)
    (carrier : ∀ i, BeforeCut W F f H s (G.col u i))
    (down : ∀ i, Less f C s (G.col u (G.succ i)) (G.col u i)) :
    ∀ i, Tag f (G.col u i) (pos f s (G.col u i)) b →
      ∃ v, Stream G (Row W F f C H s b).has (Row W F f C H s b).lt v ∧ G.col v G.zero = G.col u i := by
  intro i tag
  obtain ⟨v,z,o⟩ := tail (f:=f) facts u i
  have g : Simple (numCtx M) (fun j => Tag f (G.col v j) (pos f s (G.col v j)) b) := by
    have y := G.col_def (Real.const v) (num (numId M))
    exact tagLow f y (posLow f (Real.const _) y) (Real.const _)
  have tags := G.induction g (by rwa [z]) (by
    intro j h
    obtain ⟨k,l,r⟩ := o j
    rw [l] at h
    rw [r]; exact step _ h)
  refine ⟨v,⟨?_,?_⟩,z⟩
  · intro j
    obtain ⟨k,l,_⟩ := o j
    exact ⟨by rw [l]; exact carrier _,tags _⟩
  intro j
  obtain ⟨k,l,r⟩ := o j
  rw [l,r]; exact down _

end
end R5TRBooks
