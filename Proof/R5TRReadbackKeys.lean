import R5TRReadbackCode

/-! Frozen names are read from a named family on whole mother records.
The output is a real coding all letters of one rebased height. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5TRReadback
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment
open OmegaY.PTO.Gap.SetTree (Term)
open scoped Classical R5WCode
noncomputable section
variable {M : Model} {G : Ground M} {X : Type} {Γ : Ctx M X}

/-- Column k of the lookup real gives the frozen name for one-based k.
Unused positions may be filled with any name. -/
structure Frozen (G : Ground M) where
  names : Axis M
  paid : Paid names
  lookup : M.F
  single : ∀ p, ∃! d, G.edge lookup p d
  support : ∀ p d, G.edge lookup p d → ∀ k, names.has (G.col d k)

theorem branch {x y : X → M.R} {p : X → Prop} [DecidablePred p]
    (d : Simple Γ p) (a : Real Γ x) (b : Real Γ y) : Real Γ (fun i => if p i then x i else y i) := by
  constructor
  intro Y Δ π k v t
  have dc : Simple Δ (p ∘ π) := d.comp k
  refine ((dc.and (a.graph _ k t)).or (dc.neg.and (b.graph _ k t))).congr ?_
  intro i
  by_cases h : p (π i) <;> simp [h,Function.comp]

namespace Frozen
variable (D : Frozen G)

def data (p : M.R) := (D.single p).choose

theorem dataLow {p : X → M.R} (h : Real Γ p) : Real Γ (fun i => D.data (p i)) := by
  constructor
  intro Y Δ π k x t
  refine ((h.comp k).edge G (real t) (Term.const D.lookup)).congr fun i => ?_
  exact ⟨fun b => (D.single _).choose_spec.2 _ b |>.symm,
    fun e => e ▸ (D.single _).choose_spec.1⟩

def alphabet := sum G (point G) (sum G (point G) (sum G D.names (numbers G)))

theorem alphabetPaid : Paid D.alphabet := sumPaid G _ _ (pointPaid G)
  (sumPaid G _ _ (pointPaid G) (sumPaid G _ _ D.paid (numbersPaid G)))

variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} (f : Frame path R)

theorem pr_diff : Primrec (fun z : ℕ × ℕ => z.1 - z.2) :=
  Primrec.nat_sub.comp Primrec.fst Primrec.snd

def letter (R : RawModel M.pred) (p : M.R) (a H i : M.N) :=
  let t := program pr_token R (G.pack H i)
  let k := program pr_diff R (G.pack t (G.succ G.one))
  let host := G.succ (program pr_number R a)
  if t = G.zero then stop G else if t = G.one then embed G (stop G) else
    embed G (embed G (if M.pred lessIndex k host then
      G.pair (G.numeral G.zero) (G.col (D.data p) k)
    else embed G (G.numeral (program pr_diff R (G.pack k host)))))

theorem letterMem (R : RawModel M.pred) (p : M.R) (a H i : M.N) :
    D.alphabet.has (D.letter R p a H i) := by
  unfold letter
  dsimp only
  split
  · exact .inl ⟨_,rfl,rfl⟩
  split
  · exact .inr ⟨_,.inl ⟨_,rfl,rfl⟩,rfl⟩
  refine .inr ⟨_,.inr ⟨_,?_,rfl⟩,rfl⟩
  split
  · exact .inl ⟨_,D.support _ _ (D.single p).choose_spec.1 _,rfl⟩
  exact .inr ⟨_,⟨_,rfl⟩,rfl⟩

theorem letterLow (R : RawModel M.pred) {p : X → M.R} {a H i : X → M.N}
    (pv : Real Γ p) (av : Local.Num Γ a) (hv : Local.Num Γ H) (iv : Local.Num Γ i) :
    Real Γ (fun u => D.letter R (p u) (a u) (H u) (i u)) := by
  have t := Frame.appLow (R:=R) (program_pr pr_token) (hv.pair G iv)
  have k := Frame.appLow (R:=R) (program_pr pr_diff) (t.pair G (Local.Num.const (G.succ G.one)))
  have host := (Frame.appLow (R:=R) (program_pr pr_number) av).next G
  have offset := Frame.appLow (R:=R) (program_pr pr_diff) (k.pair G host)
  have one : Real Γ (fun _ => G.numeral G.one) := Real.const _
  exact branch (t.eq (Local.Num.const G.zero)) (Real.const _) (branch
    (t.eq (Local.Num.const G.one)) (Real.const _) (one.pair G (one.pair G
      (branch (k.lt host) ((Real.const _).pair G (G.col_def (D.dataLow pv) k))
        (one.pair G (offset.numeral G))))))

def Whole (R : RawModel M.pred) (p : M.R) (a H : M.N) (x : M.R) :=
  ∀ i, G.col x i = D.letter R p a H i

theorem existsWhole (R : RawModel M.pred) (p : M.R) (a H : M.N) :
    ∃! x, D.Whole R p a H x := by
  obtain ⟨x,e⟩ := G.of_bits (P:=fun i j => M.lower j (D.letter R p a H i))
    (fun u v => (num v).mem (D.letterLow R (Real.const _) (Local.Num.const _)
      (Local.Num.const _) (num u)))
  have got : D.Whole R p a H x := fun i => M.real_ext (e i)
  refine ⟨x,got,fun y h => ?_⟩
  by_contra n
  obtain ⟨i,_,d⟩ := Words.first G n
  exact d ((h i).trans (got i).symm)

theorem wholeLow (R : RawModel M.pred) {p x : X → M.R} {a H : X → M.N}
    (pv : Real Γ p) (av : Local.Num Γ a) (hv : Local.Num Γ H) (xv : Real Γ x) :
    Simple Γ (fun u => D.Whole R (p u) (a u) (H u) (x u)) := by
  exact allN fun _ k _ t => (G.col_def (xv.comp k) (num t)).eq
    (D.letterLow R (pv.comp k) (av.comp k) (hv.comp k) (num t))

include f in
theorem padded (facts : Facts M) {p x : M.R} {a H i : M.N} (h : D.Whole R p a H x)
    (e : ¬ M.pred lessIndex i (program pr_length R H)) : G.col x i = stop G := by
  have zero : program pr_token R (G.pack H i) = G.zero := by
    unfold Ground.pack Ground.zero
    rw [f.p.pack,f.p.zero]
    exact padding R facts e
  rw [h i]
  unfold letter
  dsimp only
  rw [if_pos zero]
end Frozen
end
end R5TRReadback
