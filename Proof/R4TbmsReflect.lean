import R4TbmsTower

/-! A large ordinary branch forces a genuine smaller global return,
    at most two stages lower. Everything here is about actual paths. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R4Tbms
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested Further.Ferry
open scoped Ordinal
noncomputable section
variable {n : ℕ} {Y Z : Diagram}

/-- The witness includes a finite continuation of the specified original address. -/
def Return (Y : Diagram) (n : ℕ) : Prop :=
  ∃ is : List ℕ, let Z := run op Y is
                 Gate Z ∧ Tower.rank n < R Z ∧ R Z < R Y

theorem row_not_gate (i : ℕ) : ¬ Gate (row i) := by
  rintro ⟨V,B,a,b,h,_,_,e⟩
  have f := congrArg (fun X => (active X).pts.head?) e
  simp only [row_eq,lead,lastLine,Next.Twin.r4,List.head?_cons,Option.some.injEq] at f
  unfold atRow at f;omega

theorem gate_reflect (hn : 1 ≤ n) (b : Built (R four) Y) (ordinary : ¬ Gate Y)
    (large : Tower.rank (n+2) ≤ R Y) : Return Y n := by
  by_contra missing
  have gate : Fence (Order.succ (R Y)) (Tower.rank n) := by
    intro Z p lt g
    have l := Order.lt_succ_iff.mp lt
    have ne : R Z ≠ R Y := fun h => ordinary (same_rank p b.1 h ▸ g)
    obtain ⟨is,rfl⟩ := (sound030.ofPath b.1).paths.mpr (order_path b.1 p l)
    exact le_of_not_gt fun h => missing ⟨is,g,h,l.lt_of_ne ne⟩
  obtain ⟨γ,l,h⟩ := uniform_two hn gate
  exact (large.trans (h _ b (Order.lt_succ _))).not_gt l

theorem row_reflect (hn : 1 ≤ n) (i : ℕ) (large : Tower.rank (n+2) ≤ R (row i)) :
    Return (row i) n := gate_reflect hn (row_built _) (row_not_gate _) large

theorem first_reflect (hn : 1 ≤ n) (large : Tower.rank (n+2) ≤ R Next.Twin.first) :
    Return Next.Twin.first n := by
  by_contra missing
  apply large.not_gt
  apply first_two hn
  intro Z p lt g
  obtain ⟨is,rfl⟩ := (sound030.ofPath first_path).paths.mpr (order_path first_path p lt.le)
  exact le_of_not_gt fun h => missing ⟨is,g,h,lt⟩

/-- None of the previously bounded Grove or Crowned diagrams can witness a
    return above the third stage. -/
theorem outside_grove (hn : 3 ≤ n) (h : Tower.rank n < R Z) :
    ¬ Grove.Built (R four) Z ∧ ¬ Grove.Crowned (R four) Z ∧ R Grove.point < R Z := by
  obtain ⟨γ,l,b,c⟩ := grove_three
  have s := (l.trans_le (Tower.increasing.monotone hn)).trans h
  exact ⟨fun g => s.not_ge (b _ g),fun g => s.not_ge (c _ g),
    (c _ Grove.point_crowned).trans_lt s⟩

def Unbounded (Y : Diagram) := ∀ n, 3 ≤ n → Return Y n

theorem Unbounded.le (h : Unbounded Y) : type Before ≤ R Y := by
  change tbmsType ≤ R Y
  rw [native_delta,Tower.delta]
  apply Ordinal.iSup_le_iff.mpr
  intro i
  obtain ⟨_,_,l,u⟩ := h (max i 3) (le_max_right _ _)
  exact (Tower.increasing.monotone (le_max_left _ _)).trans (l.trans u).le

theorem row_iff (i : ℕ) : type Before ≤ R (row i) ↔ Unbounded (row i) := by
  refine ⟨fun l n hn => row_reflect (by omega) _ ?_,Unbounded.le⟩
  exact ((Tower.below _).trans_eq native_delta.symm).le.trans l

theorem first_iff_unbounded : type Before ≤ R Next.Twin.first ↔ Unbounded Next.Twin.first := by
  refine ⟨fun l n hn => first_reflect (by omega) ?_,Unbounded.le⟩
  exact ((Tower.below _).trans_eq native_delta.symm).le.trans l

theorem first_gt : type Before < R Next.Twin.first ↔ ∃ i, Unbounded (row i) := by
  constructor
  · rw [exact_first,Ordinal.lt_iSup_iff]
    rintro ⟨i,h⟩;exact ⟨i,(row_iff _).mp h.le⟩
  rintro ⟨i,h⟩;exact ((row_iff _).mpr h).trans_lt (below _)

theorem first_eq : R Next.Twin.first = type Before ↔
    Unbounded Next.Twin.first ∧ ∀ i, ¬ Unbounded (row i) := by
  rw [←first_iff_unbounded,←not_exists,←first_gt,not_lt]
  exact ⟨fun h => ⟨h.ge,h.le⟩,fun h => le_antisymm h.2 h.1⟩

theorem row_prefix (p : Path IBLP.D Z) (i : ℕ) (l : R (row i) ≤ R Z)
    (u : R Z < R Next.Twin.first) : row i <+: Z := by
  rw [exact_first,Ordinal.lt_iSup_iff] at u
  obtain ⟨j,h⟩ := u
  have mono : StrictMono (fun k => R (row k)) := strictMono_nat_of_lt_succ Further.Ferry.strict
  have ij : i < j := mono.lt_iff_lt.mp (l.trans_lt h)
  refine force_prefix (row_path i) (order_path (row_path j) p h.le) ?_ l
  rw [←Further.Ferry.actual,←Further.Ferry.actual]
  exact (sound030.ofPath first_path).nested (by omega)

theorem gate_cofinal (eq : R Next.Twin.first = type Before) (i : ℕ) :
    ∃ is : List ℕ, let Z := run op Next.Twin.first is
                   Gate Z ∧ row i <+: Z ∧ R (row i) < R Z ∧ R Z < type Before ∧
                   ¬ Grove.Built (R four) Z ∧ ¬ Grove.Crowned (R four) Z ∧ R Grove.point < R Z := by
  obtain ⟨n,h⟩ := Tower.exists_gt (((below i).trans_eq eq).trans_eq native_delta)
  obtain ⟨is,g,l,u⟩ := (first_eq.mp eq).1 (max n 3) (le_max_right _ _)
  have p := first_path.trans ((sound030.ofPath first_path).paths.mp ⟨is,rfl⟩)
  have r := (h.trans_le (Tower.increasing.monotone (le_max_left _ _))).trans l
  exact ⟨is,g,row_prefix p i r.le u,r,u.trans_eq eq,outside_grove (le_max_right _ _) l⟩

theorem extracted (eq : R Next.Twin.first = type Before) :
    ∃ pick : ℕ → List ℕ, let Z := fun i => run op Next.Twin.first (pick i)
                        (∀ i, Gate (Z i) ∧ row i <+: Z i ∧ R (row i) < R (Z i) ∧ R (Z i) < type Before ∧
                          ¬ Grove.Built (R four) (Z i) ∧ ¬ Grove.Crowned (R four) (Z i)) ∧
                        type Before = ⨆ i, R (Z i) := by
  choose pick good using gate_cofinal eq
  refine ⟨pick,fun i => ⟨(good i).1,(good i).2.1,(good i).2.2.1,(good i).2.2.2.1,
    (good i).2.2.2.2.1,(good i).2.2.2.2.2.1⟩,?_⟩
  refine le_antisymm ?_ (Ordinal.iSup_le_iff.mpr fun i => (good i).2.2.2.1.le)
  rw [←eq,exact_first]
  exact Ordinal.iSup_le_iff.mpr fun i => (good i).2.2.1.le.trans
    (Ordinal.le_iSup (fun j => R (run op Next.Twin.first (pick j))) i)

#print axioms row_not_gate
#print axioms gate_reflect
#print axioms row_reflect
#print axioms first_reflect
#print axioms outside_grove
#print axioms row_iff
#print axioms first_iff_unbounded
#print axioms first_gt
#print axioms first_eq
#print axioms gate_cofinal
#print axioms extracted
end
end OrdinalBridge.TbmsLower.Higher.Multi.R4Tbms
