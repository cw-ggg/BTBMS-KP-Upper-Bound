import R5TRSplitFirst
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRSplit
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame
open OmegaY.PTO.Gap.SetTree (Term)
open scoped Classical
variable {M : Model} {G : Ground M} {X : Type} {Γ : Ctx M X}
  [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred) (D : Frozen G)

def Digit (p : M.R) (a H i : M.N) (y : M.R) :=
  (i < total R (owner R a) H ∧ ∃ b, Key D R p a H (root R a H i) (root R a H (R.S i)) b ∧
    embed G b = y) ∨ (¬ i < total R (owner R a) H ∧ stop G = y)

def Row (p : M.R) (a H : M.N) (v : M.R) := ∀ i, Digit R D p a H i (G.col v i)

variable {R} {m : ℕ} {path : R5TRClock.Path m G} (f : Frame path R)

include f in
theorem digitLow {p y : X → M.R} {a H i : X → M.N} (d : Real Γ p) (u : Local.Num Γ a)
    (v : Local.Num Γ H) (b : Local.Num Γ i) (w : Real Γ y) :
    Simple Γ (fun j => Digit R D (p j) (a j) (H j) (i j) (y j)) := by
  have o := ((appLow (R:=R) (program_pr pr_number) u).next G).pair G v
  have t := b.lt (appLow (R:=R) (program_pr pr_total) o)
  have l := appLow (R:=R) (program_pr pr_place) (o.pair G b)
  have r := appLow (R:=R) (program_pr pr_place) (o.pair G (b.next G))
  unfold Digit total root startAt owner
  rw [←f.p.pack,←f.p.succ]
  simp only [R.less] at t
  exact (t.and (exR fun _ k _ c => (keyLow D f (d.comp k) (u.comp k) (v.comp k) (l.comp k)
    (r.comp k) (real c)).and (((Real.const _).pair G (real c)).eq (w.comp k)))).or
    (t.neg.and ((Real.const _).eq w))

include f in
theorem rowLow {p y : X → M.R} {a H : X → M.N} (d : Real Γ p) (u : Local.Num Γ a)
    (v : Local.Num Γ H) (w : Real Γ y) : Simple Γ (fun i => Row R D (p i) (a i) (H i) (y i)) :=
  allN fun _ k _ c => digitLow D f (d.comp k) (u.comp k) (v.comp k) (num c)
    (G.col_def (w.comp k) (num c))

include f in
theorem digitExists (facts : Facts M) (p : M.R) (a H i : M.N) : ∃! y, Digit R D p a H i y := by
  by_cases g : i < total R (owner R a) H
  · obtain ⟨b,v,h⟩ := keyExists D f facts p a H (root R a H i) (root R a H (R.S i))
    refine ⟨_,.inl ⟨g,b,v,rfl⟩,fun y t => ?_⟩
    obtain ⟨_,z,d,rfl⟩ := t.resolve_right (fun e => e.1 g)
    rw [h z d]
  exact ⟨_,.inr ⟨g,rfl⟩,fun _ t => (t.resolve_left (fun e => g e.1)).2.symm⟩

include f in
theorem rowExists (facts : Facts M) (p : M.R) (a H : M.N) : ∃! y, Row R D p a H y := by
  let y i := (digitExists D f facts p a H i).choose
  have one i := (digitExists D f facts p a H i).choose_spec
  have low : R5TRPropagate.Numeric M y := by
    intro Y Δ i d
    constructor
    intro Z Θ π k t e
    refine (digitLow D f (Real.const p) (Local.Num.const a) (Local.Num.const H) (d.comp k)
      (real e)).congr fun j => ?_
    exact ⟨fun h => ((one _).2 _ h).symm,fun h => h ▸ (one _).1⟩
  obtain ⟨v,e⟩ := G.of_bits (P:=fun i j => M.lower j (y i))
    (fun i j => (num j).mem (low (num i)))
  have eq (i) : G.col v i = y i := M.real_ext (e i)
  refine ⟨v,fun i => by rw [eq]; exact (one _).1,fun z h => ?_⟩
  by_contra ne
  obtain ⟨i,_,g⟩ := Words.first G ne
  exact g (((one _).2 _ (h i)).trans (eq i).symm)

/-- On genuine offers, the graph uses the original slot and mother. -/
def Reads (t v : M.R) := ∃ s a j d k H,
  t = G.pair (Rows.key G t) (name G s a j d) ∧ f.At s a j k H ∧
    Row R D (mother G s a d) a H v

theorem readsLow : Binary (M:=M) (Reads D f) := by
  intro _ _ _ _ t v
  refine exN ?_
  intro _ _ _ u _ b
  refine exN ?_
  intro _ _ _ w _ c
  refine exN ?_
  intro _ _ _ i _ e
  refine exR ?_
  intro _ _ _ r _ g
  refine exN ?_
  intro _ _ _ h _ y
  refine exN ?_
  intro _ _ _ l _ z
  have dr := h.trans l
  have jr := r.trans dr
  have ar := i.trans jr
  have sr := w.trans ar
  have m := u.trans sr
  have s := num (sr.num b)
  have a := num (ar.num c)
  have j := num (jr.num e)
  have d := real (dr.real g)
  exact ((real (m.real t)).eq ((Rows.keyLow (m.real t)).pair G (nameLow s a j d))).and
    ((f.atLow s a j (num (l.num y)) (num z)).and
      (rowLow D f (((s.pair G a).numeral G).pair G d) a (num z) (real (m.real v))))

def graph := (binary_family G (readsLow D f)).choose

theorem readGraph (t v : M.R) : G.edge (graph D f) t v ↔ Reads D f t v :=
  (binary_family G (readsLow D f)).choose_spec t v
end
end R5TRSplit
