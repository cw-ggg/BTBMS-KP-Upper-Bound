import R5TRCursorLocal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
namespace R5TRCursor
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRHigher R5TRBooks
open R5TRAssembly R5TRHigher.Join
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {X : Type} {Γ : Ctx M X}
variable {A B : Axis M} {w x y : M.R}

open scoped Classical in
def liftLetter (G : Ground M) (x : M.R) :=
  if x = stop G then stop G else right G (left G (G.col x G.one))

theorem liftStop : liftLetter G (stop G) = stop G := by rw [liftLetter,if_pos rfl]

theorem liftRight (x : M.R) : liftLetter G (right G x) = right G (left G x) := by
  rw [liftLetter,if_neg (show right G x ≠ stop G from Ne.symm (apart _ _))]; unfold right; rw [(R5TRBooks.sides G _ _).2]

theorem liftMem (h : (alphabet G A).has x) (B : Axis M) :
    (alphabet G (sum G A B)).has (liftLetter G x) := by
  rcases h with ⟨_,e,rfl⟩|⟨_,k,rfl⟩
  · rw [show _ = G.numeral G.zero from e]
    exact liftStop (G:=G) ▸ (show (alphabet G (sum G A B)).has (stop G) from .inl ⟨_,rfl,rfl⟩)
  erw [liftRight]; exact rhs _ (lhs _ k)

theorem liftLt (a : (alphabet G A).has x) (b : (alphabet G A).has y) (B : Axis M) :
    (alphabet G (sum G A B)).lt (liftLetter G x) (liftLetter G y) ↔ (alphabet G A).lt x y := by
  rcases a with ⟨_,e,rfl⟩|⟨x,h,rfl⟩
  · rw [show _ = G.numeral G.zero from e] at *
    erw [liftStop]
    rcases b with ⟨_,v,rfl⟩|⟨_,k,rfl⟩
    · rw [show _ = G.numeral G.zero from v]; erw [liftStop]
      exact iff_of_false (fun l => (unlow l).1 rfl) (fun l => (unlow l).1 rfl)
    erw [liftRight]
    exact iff_of_true (cross e (lhs _ k)) (cross e k)
  erw [liftRight]
  rcases b with ⟨_,v,rfl⟩|⟨_,k,rfl⟩
  · rw [show _ = G.numeral G.zero from v]; erw [liftStop]
    exact iff_of_false (fun l => back l) (fun l => back l)
  erw [liftRight]
  exact ⟨fun l => high _ h k (unlow (unhigh l)),fun l => high _ (lhs _ h) (lhs _ k) (low _ h (unhigh l))⟩

theorem available (G : Ground M) (w : M.R) : ∃ v, ∀ i, G.col v i = liftLetter G (G.col w i) := by
  classical
  apply tabulate
  intro _ _ _ i
  have k := G.col_def (Real.const w) i
  unfold liftLetter
  exact branch (k.eq (Real.const _)) (Real.const _)
    ((Real.const _).pair G ((Real.const _).pair G (G.col_def k (Local.Num.const _))))

def liftWord (G : Ground M) (w : M.R) := (available G w).choose

theorem liftAt (G : Ground M) (w : M.R) (i : M.N) :
    G.col (liftWord G w) i = liftLetter G (G.col w i) := (available G w).choose_spec _

theorem liftHas (h : (words G A).has w) (B : Axis M) : (words G (sum G A B)).has (liftWord G w) := by
  obtain ⟨i,e⟩ := h.2.2
  refine ⟨fun k => by rw [liftAt]; exact liftMem (h.1 _) B,?_,i,by rw [liftAt,e,liftStop]⟩
  intro j k l
  rw [liftAt,liftAt,liftLt (h.1 j) (h.1 k) B]
  exact h.2.1 j k l

theorem liftOld (G : Ground M) (B : Axis M) (w : M.R) : ¬involves G B (liftWord G w) := by
  rintro ⟨j,b,_,h⟩
  rw [liftAt,liftLetter] at h
  split at h
  · exact apart _ _ h
  exact apart _ _ (G.pair_eq h).2

theorem liftWins {j : M.N} (a : (words G A).has x) (b : (words G A).has y) (B : Axis M)
    (h : Words.wins G (alphabet G A) x y j) :
    Words.wins G (alphabet G (sum G A B)) (liftWord G x) (liftWord G y) j := by
  refine ⟨fun i l => by rw [liftAt,liftAt,h.1 i l],?_⟩
  rw [liftAt,liftAt,liftLt (a.1 _) (b.1 _) B]; exact h.2

theorem liftPush {c : M.R} (a : (words G A).has x) (b : (words G A).has y) (B : Axis M)
    (h : Push G (alphabet G A) (stop G) x c y) :
    Push G (alphabet G (sum G A B)) (stop G) (liftWord G x) (liftLetter G c) (liftWord G y) := by
  obtain ⟨j,r,e,t⟩ := h
  exact ⟨j,liftWins a b B r,by rw [liftAt,e],fun k l => by rw [liftAt,t k l,liftStop]⟩

theorem liftInj (p : Paid A) (a : (words G A).has x) (b : (words G A).has y)
    (h : liftWord G x = liftWord G y) : x = y := by
  have f {x y} (a : (words G A).has x) (b : (words G A).has y)
      (h : liftWord G x = liftWord G y) (l : (words G A).lt x y) : False := by
    obtain ⟨i,w⟩ := l
    have r := liftWins a b (point G) w
    rw [h] at r
    exact (wordsPaid G _ (sumPaid G _ _ p (pointPaid G))).order.irrefl _ (liftHas b _) ⟨_,r⟩
  exact (((wordsPaid G _ p).order.tri _ _ a b).resolve_left (f a b h)).resolve_right (f b a h.symm)

open scoped Classical in
def unlift (G : Ground M) (A : Axis M) (w : M.R) :=
  if h : ∃ t, (words G A).has t ∧ liftWord G t = w then h.choose else blank G

theorem unliftAt (p : Paid A) (h : (words G A).has x) : unlift G A (liftWord G x) = x := by
  have e : ∃ t, (words G A).has t ∧ liftWord G t = liftWord G x := ⟨x,h,rfl⟩
  rw [unlift,dif_pos e]
  exact liftInj p e.choose_spec.1 h e.choose_spec.2
end
end R5TRCursor
