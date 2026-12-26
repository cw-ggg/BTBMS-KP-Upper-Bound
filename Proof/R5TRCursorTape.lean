import R5TRCursorPush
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
variable {A : Axis M}

theorem pushLow (d : A.Defined) {u v c : X → M.R} (p : Real Γ u) (q : Real Γ v) (b : Real Γ c) :
    Simple Γ (fun z => Push G A (stop G) (u z) (right G (c z)) (v z)) := by
  refine exN ?_
  intro _ _ _ r _ i
  refine (Words.winsLow G A d (p.comp r) (q.comp r) (num i)).and
    (((G.col_def (q.comp r) (num i)).eq ((Real.const _).pair G (b.comp r))).and (allN ?_))
  exact fun _ k _ j => ((num (k.num i)).lt (num j)).imp
    ((G.col_def (q.comp (r.trans k)) (num j)).eq (Real.const _))

theorem update (G : Ground M) (t : M.R) (j : M.N) (w : M.R) :
    ∃ d, G.col d (G.succ j) = w ∧ ∀ i, ¬M.pred lessIndex j i → G.col d i = G.col t i := by
  classical
  obtain ⟨d,h⟩ := tabulate G (fun i => if i = G.succ j then w else G.col t i)
    (fun i => branch (i.eq (Local.Num.const _)) (Real.const _) (G.col_def (Real.const _) i))
  exact ⟨d,by rw [h,if_pos rfl],fun i l => by rw [h,if_neg (show i ≠ G.succ j from fun e => l (e.symm ▸ G.ar.lt_succ _))]⟩
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {f : Frame path R} {facts : Facts M} {a : Start f facts}
variable {s : Stage G} {n : ℕ} {x t : M.R}

structure Setup (a : Start f facts) (n : ℕ) (s : Stage G) : Prop where
  letters : (alphabet G (sum G s.colors (a.rows n s).colors)).Defined
  cuts : (a.segment n s).Defined

theorem setup (old : Paid s.colors) (pay : Paid (a.rows n s).colors) : Setup a n s :=
  ⟨(sumPaid G _ _ (pointPaid G) (sumPaid G _ _ old pay)).low,(cutsPaid G _ _ a.w old pay).low⟩

local notation "H" => Rows.colors (a.rows n s)
local notation "A" => sum G (Stage.colors s) H
local notation "W" => words G A

def Cell (a : Start f facts) (n : ℕ) (s : Stage G) (x : M.R) (j : M.N) (b c : M.R) :=
  (words G (sum G s.colors (a.rows n s).colors)).has c ∧ Fresh G (a.rows n s).colors c ∧
    ∃ y, Pigment a (n+1) x j y ∧ Push G (alphabet G (sum G s.colors (a.rows n s).colors))
      (stop G) b (right G y) c

def Tape (a : Start f facts) (n : ℕ) (s : Stage G) (x : M.R) (l : M.N) (t : M.R) :=
  G.col t (endAt f n x) = blank G ∧ ∀ j, j < l → endAt f n x ≤ j →
    Cell a n s x j (G.col t j) (G.col t (G.succ j))

theorem cellLow (d : Setup a n s) {x b c : X → M.R} {j : X → M.N}
    (v : Real Γ x) (i : Local.Num Γ j) (p : Real Γ b) (u : Real Γ c) :
    Simple Γ (fun z => Cell a n s (x z) (j z) (b z) (c z)) := by
  refine (u.unary (Words.defined G _ (stop G) d.letters).has).and ((exR ?_).and (exR ?_))
  · intro _ _ _ r _ y
    exact ((a.rows n s).colorsLow.has y).and
      ((G.col_def (u.comp r) (Local.Num.const _)).eq ((Real.const _).pair G ((Real.const _).pair G (real y))))
  exact fun _ r _ y => (pigmentLow a _ (v.comp r) (i.comp r) (real y)).and
    (pushLow d.letters (p.comp r) (u.comp r) (real y))

theorem tapeLow (d : Setup a n s) {x t : X → M.R} {l : X → M.N}
    (v : Real Γ x) (i : Local.Num Γ l) (p : Real Γ t) :
    Simple Γ (fun z => Tape a n s (x z) (l z) (t z)) := by
  refine ((G.col_def p (endLow f n v)).eq (Real.const _)).and (allN ?_)
  intro _ _ _ r _ j
  have b := (num j).lt (i.comp r)
  have c := ((num j).lt (endLow f n (v.comp r))).neg
  rw [R.less] at b c
  simp only [not_lt] at c
  exact b.imp (c.imp (cellLow d (v.comp r) (num j) (G.col_def (p.comp r) (num j))
    (G.col_def (p.comp r) ((num j).next G))))

theorem priorCell {l : M.N} (h : Tape a n s x l t) {j : M.N} (lo : endAt f n x < j)
    (hi : j ≤ l) : (W).has (G.col t j) ∧ Fresh G H (G.col t j) := by
  obtain ⟨i,rfl⟩ := (G.ar.pred j).resolve_left (by
    intro e; rw [e,f.p.zero,R.z] at lo; exact (not_lt.mpr (R.M.zero _) lo))
  have lt := G.ar.lt_succ i
  rw [R.less] at lt
  have le : endAt f n x ≤ i := by
    rw [f.p.succ,R.s] at lo
    exact R.M.lt_next_iff.mp lo
  have e := h.2 i (lt.trans_le hi) le
  exact ⟨e.1,e.2.1⟩

theorem existsTape (d : Setup a n s) {J : Program a} {u : Program.State a s}
    (v : J.Trace n s u) (y : G.edge (a.prev s) (last G) x) :
    ∃ t, Tape a n s x (endAt f (n+1) x) t := by
  let P := fun l => l ≤ endAt f (n+1) x → ∃ t, Tape a n s x l t
  have low : Simple (numCtx M) P := by
    have z := ((Local.Num.const (endAt f (n+1) x)).lt (num (numId M))).neg
    rw [R.less] at z
    simp only [not_lt] at z
    exact z.imp (exR fun _ r _ t => tapeLow d (Real.const _) (num (r.num (numId M))) (real t))
  suffices ∀ l, P l from this _ le_rfl
  apply G.induction low
  · intro _
    obtain ⟨t,h⟩ := tabulate G (fun _ => blank G) (fun _ => Real.const _)
    refine ⟨t,h _,fun i b => ?_⟩
    rw [Ground.zero,f.p.zero,R.z] at b
    exact (not_lt.mpr (R.M.zero _) b).elim
  intro j ih hj
  have lt := G.ar.lt_succ j
  rw [R.less] at lt
  obtain ⟨t,h⟩ := ih (lt.le.trans hj)
  by_cases lo : endAt f n x ≤ j
  · obtain ⟨c,g,m,k⟩ := colours v y (lt.trans_le hj)
    have first : (W).has (G.col t j) ∧ (Fresh G H (G.col t j) ∨ ∃ b, (H).has b ∧ c = right G b) := by
      rcases lo.eq_or_lt with eq|b
      · exact ⟨by rw [←eq,h.1]; exact emptyWord _ _,.inr (k eq.symm)⟩
      exact (priorCell h b le_rfl).imp_right Or.inl
    obtain ⟨w,z,r,p⟩ := extend d.letters first.1 m first.2
    obtain ⟨t',e,o⟩ := update G t j w
    refine ⟨t',(o _ (by rw [R.less]; exact not_lt.mpr lo)).trans h.1,?_⟩
    intro i b l
    rcases Words.beforeNext G (n:=j) (i:=i) (by rw [R.less]; exact b) with q|rfl
    · have il := q
      rw [R.less] at il
      rw [o i (by rw [R.less]; exact not_lt.mpr il.le),o _ ((G.ar.succ i j).mpr q)]
      exact h.2 i il l
    rw [e,o _ (G.ar.linear.irrefl _)]
    exact ⟨z,r,c,g,p⟩
  refine ⟨t,h.1,?_⟩
  intro i b l
  rcases Words.beforeNext G (n:=j) (i:=i) (by rw [R.less]; exact b) with q|rfl
  · rw [R.less] at q; exact h.2 _ q l
  exact (lo l).elim
end
end R5TRCursor
