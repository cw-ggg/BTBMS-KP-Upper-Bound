import R5TRAssemblyClock
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
namespace R5TRAssembly
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRHigher R5TRBooks
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {W : Window G} {F H L S : M.F} {P : Axis M} {facts : Facts M} {n : ℕ} {q tok : M.R}

open R5TRHigher.Join
namespace Page
variable (p d : Page G) {s t x : M.R} {a : Start f facts}

open scoped Classical in
def joint : Cursor G where
  atCut s y := if G.col s G.zero = G.numeral G.zero then p.cursor.atCut (G.col s G.one) y
    else d.cursor.atCut (G.col s G.one) y
  low := by
    intro _ _ _ _ i y
    constructor
    intro _ _ _ r _ j
    have v := G.col_def (i.comp r) (Local.Num.const G.one)
    have c := (G.col_def (i.comp r) (Local.Num.const G.zero)).eq (Real.const (G.numeral G.zero))
    refine ((c.and ((p.cursor.low v (y.comp r)).eq (num j))).or
      (c.neg.and ((d.cursor.low v (y.comp r)).eq (num j)))).congr ?_
    intro w
    dsimp only [Function.comp_apply]
    split <;> simp_all only [true_and,false_and,not_false_eq_true,not_true_eq_false,or_false,false_or]

def join : Page G := ⟨sum G p.axis d.axis,sumPaid G _ _ p.paid d.paid,p.entry,p.low,
  p.joint d,(coded G p.marks d.marks).choose⟩

section
omit [LinearOrder M.N] [Zero M.N]
theorem markL (s x : M.R) : G.edge (p.join d).marks (left G s) x ↔ G.edge p.marks s x :=
  (coded G p.marks d.marks).choose_spec.1 s x

theorem markR (s x : M.R) : G.edge (p.join d).marks (right G s) x ↔ G.edge d.marks s x :=
  (coded G p.marks d.marks).choose_spec.2 s x

theorem cutL (s x : M.R) : (p.join d).cursor.atCut (left G s) x = p.cursor.atCut s x := by
  simp only [join,joint,left,(R5TRBooks.sides G _ _).1,(R5TRBooks.sides G _ _).2,if_true]

theorem cutR (s x : M.R) : (p.join d).cursor.atCut (right G s) x = d.cursor.atCut s x := by
  have ne : G.numeral G.one ≠ G.numeral G.zero := fun e => G.ar.succ_ne _ (G.numeral_inj e)
  unfold join joint right
  dsimp only
  rw [(R5TRBooks.sides G (G.numeral G.one) s).1,(R5TRBooks.sides G (G.numeral G.one) s).2,if_neg ne]

theorem xLeft (s x : M.R) : (p.join d).XAt (left G s) x ↔ p.XAt s x := by
  refine ⟨fun h => ⟨h.1,fun i hi l => (p.markL d _ _).mp
    (h.2 _ (lhs _ hi) (R5TRHigher.Join.low _ hi l))⟩,fun h => ⟨h.1,?_⟩⟩
  rintro _ (⟨_,u,rfl⟩|⟨_,_,rfl⟩) l
  · exact (p.markL d _ _).mpr (h.2 _ u (unlow l))
  exact (back l).elim

structure Last (t : M.R) : Prop where
  mem : p.axis.has t
  max : ∀ s, p.axis.has s → s = t ∨ p.axis.lt s t

end
-- The right domain is exactly the previous last selection.
theorem xRight (g : p.Sound a) (l : p.Last t) (e : d.entry = G.edge p.marks t)
    (s : M.R) (hs : d.axis.has s) (x : M.R) : (p.join d).XAt (right G s) x ↔ d.XAt s x := by
  refine ⟨fun h => ⟨by rw [e]; exact (markL _ _ _ _).mp (h.2 _ (lhs _ l.mem) (cross l.mem hs)),
    fun _ ht r => (markR _ _ _ _).mp (h.2 _ (rhs _ ht) (high _ ht hs r))⟩,?_⟩
  intro h
  have mark := h.1
  rw [e] at mark
  have v := (g.prev t l.mem x mark).1
  refine ⟨v.1,?_⟩
  rintro _ (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩) u
  · apply (markL _ _ _ _).mpr
    rcases l.max i hi with rfl|r
    · exact mark
    exact v.2 _ hi r
  exact (markR _ _ _ _).mpr (h.2 _ hi (unhigh u))

variable {p d}

theorem carry {u v : M.R} (g : p.Sound a) (h : p.axis.has u)
    (mark : ∀ x, G.edge d.marks v x ↔ G.edge p.marks u x)
    (cut : ∀ x, d.cursor.atCut v x = p.cursor.atCut u x)
    (dom : ∀ x, d.XAt v x ↔ p.XAt u x) :
    (∀ x, G.edge d.marks v x → d.XAt v x ∧ ∃ b, Tag f x (d.cursor.atCut v x) b) ∧
    ∀ b, (names a.W).has b → ∀ y, Chosen G a.P (d.row a v b) y →
      (d.First a v b ∨ d.Keep a v b) → ∀ i, G.edge d.marks v (G.col y i) := by
  have eq (b) : d.row a v b = p.row a u b := by
    refine axisEq ?_ ?_
    · intro x; simp only [row,dom,cut]
    intro x y; simp only [row,cmp,cut]
  simp only [mark,cut,dom,First,Keep,Family,eq]
  exact ⟨g.prev _ h,g.picks _ h⟩

theorem joined (g : p.Sound a) (k : d.Sound a) (l : p.Last t) (e : d.entry = G.edge p.marks t) :
    (p.join d).Sound a := by
  have leftAt (s) (h : p.axis.has s) := carry (d:=p.join d) g h (p.markL d s) (p.cutL d s) (p.xLeft d s)
  have rightAt (s) (h : d.axis.has s) := carry (d:=p.join d) k h (p.markR d s) (p.cutR d s) (p.xRight d g l e s h)
  refine ⟨g.source,?_,?_⟩
  · rintro _ (⟨s,h,rfl⟩|⟨s,h,rfl⟩)
    · exact (leftAt s h).1
    exact (rightAt s h).1
  rintro _ (⟨s,h,rfl⟩|⟨s,h,rfl⟩)
  · exact (leftAt s h).2
  exact (rightAt s h).2

omit [LinearOrder M.N] [Zero M.N] in
theorem lastCuts {A B : Axis M} (k : d.axis = cuts G A B) (p : Page G) : (p.join d).Last (right G (last G)) := by
  have r : d.axis.has (last G) := by rw [k]; exact .inr ⟨_,rfl,rfl⟩
  refine ⟨rhs _ r,?_⟩
  rintro _ (⟨i,h,rfl⟩|⟨i,h,rfl⟩)
  · exact .inr (cross h r)
  refine Or.imp (congrArg (right G)) (high p.axis h r) ?_
  rw [k] at h ⊢
  rcases h with ⟨_,v,rfl⟩|⟨_,v,rfl⟩
  · exact .inr (.inl ⟨⟨_,v,rfl⟩,.inl ⟨_,rfl,rfl⟩⟩)
  exact .inl (congrArg (right G) v)
end Page
end
end R5TRAssembly
