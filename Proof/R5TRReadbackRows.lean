import R5TRReadbackKeys

/-! The selected family is unchanged. Slots and comparison are compiled
from the actual state, the grade test and a frozen lookup. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5TRReadback
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment
open OmegaY.PTO.Gap.SetTree (Term)
open scoped R5WCode
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}

namespace Frozen
variable (D : Frozen G) (f : Frame path R) (n : ℕ) (selected : M.F)

def Slot (p x : M.R) := ∃ s a j d k H, p = Frame.name G s a j d ∧ f.At s a j k H ∧
  (readings path).level H = Frame.grade G n ∧ D.Whole R (Frame.mother G s a d) a H x

theorem slotLow : Binary (M:=M) (D.Slot f n) := by
  intro X Γ p x i t
  refine exN ?_
  intro _ _ _ u _ b
  refine exN ?_
  intro _ _ _ v _ c
  refine exN ?_
  intro _ _ _ w _ e
  refine exR ?_
  intro _ _ _ r _ g
  refine exN ?_
  intro _ _ _ h _ y
  refine exN ?_
  intro _ _ _ l _ z
  have dr := h.trans l
  have jr := r.trans dr
  have ar := w.trans jr
  have sr := v.trans ar
  have p' := u.trans sr
  have s := num (sr.num b)
  have a := num (ar.num c)
  have j := num (jr.num e)
  have d := real (dr.real g)
  exact ((real (p'.real i)).eq (Frame.nameLow s a j d)).and
    ((f.atLow s a j (num (l.num y)) (num z)).and
      (((Frame.levelLow (path:=path) R (num z)).eq (Local.Num.const _)).and
        (D.wholeLow R (((s.pair G a).numeral G).pair G d) a (num z) (real (p'.real t)))))

def Lt (x y : M.R) := ∃ i, Words.wins G D.alphabet x y i

omit [LinearOrder M.N] [Zero M.N] in
theorem ltLow : Binary (M:=M) D.Lt :=
  (Words.defined G D.alphabet (stop G) D.alphabetPaid.low).lt

def rows : Rows G := ⟨selected,(binary_family G (D.slotLow f n)).choose,
    (binary_family G D.ltLow).choose⟩

theorem compare (x y : M.R) : (D.rows f n selected).colors.lt x y ↔ D.Lt x y :=
  (binary_family G D.ltLow).choose_spec x y

theorem read (p : M.R) (j : M.N) (x : M.R) : (D.rows f n selected).At p j x ↔
    M.upper p selected ∧ ∃ s a d k H, p = Frame.mother G s a d ∧ f.At s a j k H ∧
      (readings path).level H = Frame.grade G n ∧ D.Whole R p a H x := by
  unfold Rows.At rows
  rw [(binary_family G (D.slotLow f n)).choose_spec]
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨s,a,l,d,k,H,h,v,y,z⟩
    obtain ⟨rfl,e⟩ := G.pair_eq h
    obtain rfl := G.numeral_inj e
    exact ⟨_,_,_,_,_,rfl,v,y,z⟩
  rintro ⟨s,a,d,k,H,rfl,v,y,z⟩
  exact ⟨_,_,_,_,_,_,rfl,v,y,z⟩

theorem allSlots {s a j k H : M.N} {d : M.R} (sel : M.upper (Frame.mother G s a d) selected)
    (v : f.At s a j k H) (h : (readings path).level H = Frame.grade G n) :
    ∃ x, (D.rows f n selected).At (Frame.mother G s a d) j x := by
  obtain ⟨x,t,_⟩ := D.existsWhole R (Frame.mother G s a d) a H
  exact ⟨x,(D.read f n selected _ _ _).mpr ⟨sel,_,_,_,_,_,rfl,v,h,t⟩⟩

theorem sources : f.Certified n (D.rows f n selected) := by
  rintro _ ⟨p,j,x,h,rfl⟩
  obtain ⟨_,s,a,d,k,H,rfl,v,y,_⟩ := (D.read f n selected _ _ _).mp h
  exact ⟨_,_,_,⟨_,d,rfl⟩,_,_,v,y⟩

theorem alphabetOf {x : M.R} (h : (D.rows f n selected).colors.has x) (i : M.N) :
    D.alphabet.has (G.col x i) := by
  obtain ⟨p,j,t⟩ := h
  obtain ⟨_,s,a,d,k,H,rfl,_,_,e⟩ := (D.read f n selected _ _ _).mp t
  rw [e i]; exact D.letterMem _ _ _ _ _

theorem linear : Linear M (D.rows f n selected).colors.has (D.rows f n selected).colors.lt := by
  have mem {x} (a : (D.rows f n selected).colors.has x) := D.alphabetOf f n selected a
  have ord := D.alphabetPaid.order
  constructor
  · intro x h l
    obtain ⟨i,_,c⟩ := (D.compare f n selected _ _).mp l
    exact ord.irrefl _ (mem h i) c
  · intro x y z a b c p q
    obtain ⟨i,s,u⟩ := (D.compare f n selected _ _).mp p
    obtain ⟨j,t,v⟩ := (D.compare f n selected _ _).mp q
    apply (D.compare f n selected _ _).mpr
    rcases Words.triN G i j with l|rfl|l
    · exact ⟨i,fun k r => (s k r).trans (t k (G.ar.linear.trans _ _ _ r l)),by rwa [←t i l]⟩
    · exact ⟨i,fun k r => (s k r).trans (t k r),ord.trans _ _ _ (mem a i) (mem b i) (mem c i) u v⟩
    exact ⟨j,fun k r => (s k (G.ar.linear.trans _ _ _ r l)).trans (t k r),by rwa [s j l]⟩
  intro x y a b
  rw [D.compare,D.compare]
  by_cases e : x = y
  · exact .inr (.inl e)
  obtain ⟨i,s,h⟩ := Words.first G e
  rcases ord.tri _ _ (mem a i) (mem b i) with l|l|l
  · exact .inl ⟨i,s,l⟩
  · exact (h l).elim
  exact .inr (.inr ⟨i,fun j r => (s j r).symm,l⟩)

theorem finite (facts : Facts M) : (D.rows f n selected).FiniteRows := by
  refine ⟨?_,?_,D.linear f n selected⟩
  · intro p
    by_cases h : ∃ s a d, p = Frame.mother G s a d
    · obtain ⟨s,a,d,rfl⟩ := h
      refine ⟨program pr_width R (R.pair (f.p.stateAt s) a),?_⟩
      intro j x t
      obtain ⟨_,u,b,e,k,H,r,v,_,_⟩ := (D.read f n selected _ _ _).mp t
      obtain ⟨rfl,rfl,_,rfl⟩ := Frame.nameInj (congrArg (fun y => G.pair y (G.numeral j)) r)
      exact bound R facts v
    refine ⟨G.zero,?_⟩
    intro j x t
    obtain ⟨_,u,b,e,_,_,r,_⟩ := (D.read f n selected _ _ _).mp t
    exact (h ⟨_,_,_,r⟩).elim
  intro p j x y t u
  obtain ⟨_,s,a,d,k,H,rfl,v,_,w⟩ := (D.read f n selected _ _ _).mp t
  obtain ⟨_,l,b,e,g,J,r,o,_,z⟩ := (D.read f n selected _ _ _).mp u
  obtain ⟨rfl,rfl,_,rfl⟩ := Frame.nameInj (congrArg (fun p => G.pair p (G.numeral j)) r)
  have eq := congrArg R.right (R.succ_injective (Eq.trans (Eq.symm o) v))
  rw [R.right_pair,R.right_pair] at eq
  subst J
  exact (D.existsWhole _ _ _ _).unique w z
end Frozen
end
end R5TRReadback
