import R5NewSmallData
import R5NewRenameSlice

/-! 非标准原始码的归纳谓词。内部数上的运算由原检查器的 PR 图给出。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof.Low.Small.Alignment
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation R5TranslateVerified
open R5TranslateLow
open Renaming (Four coded coded_plain coded_iff)
open Raw (PR PRPred)
variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}
    {D : Basis M} [OrderedBasis D] {W : Scope D} {A : Frame W}
    {B F : Bool → Obj D} {V : Obj D → Obj D → Obj D → Prop} {t : Obj D}
    {T : Tags R A B V t} {g y z : Obj D} {s : Bool} {X : Type} {τ : Input D X}

def Test (Q : Four) := PRPred (fun r z => Q r (r.left (r.left z))
  (r.right (r.left z)) (r.left (r.right z)) (r.right (r.right z)))

def location (s : Bool) (k : ℕ) : Four := fun r e p i j =>
  i < width r p ∧ ¬ (s = true ∧ k = 2 ∧ i = r.S r.zero) ∧ j = dest r k e i

def above : Four := fun r p j _ _ => r.S (dep r p) < j

theorem location_pr (s : Bool) (k : ℕ) : Test (location s k) := by
  have e := PR.id.left.left
  have p := PR.id.left.right
  have i := PR.id.right.left
  have j := PR.id.right.right
  have h := i.lt (spanP.pr.comp p)
  have d := j.eq (pr_dest k e i)
  by_cases b : s = true ∧ k = 2
  · refine (h.and ((i.eq PR.zero.succ).neg.and d)).of_iff ?_
    intro N l z U r x
    simp only [location,width,b.1,b.2,true_and]
  refine (h.and d).of_iff ?_
  intro N l z U r x
  exact ⟨fun ⟨u,v⟩ => ⟨u,fun a => b ⟨a.1,a.2.1⟩,v⟩,fun ⟨u,_,v⟩ => ⟨u,v⟩⟩

theorem above_pr : Test above :=
  (heightP.pr.comp PR.id.left.left).succ.lt PR.id.left.right

def matchesSlot (S : Table T) (F : Bool → Obj D) (s : Bool) (e p y z : Obj D) (k : ℕ) :=
  ∀ i, Here i → ∀ j, Here j → coded R (location s k) e p i j →
    coded R above p j p j ∧ ∀ v, mem v (B false) → Pool.look F false y j v → S.look z j v

theorem matches_plain (P : Pool W B F) (S : Table T) (s : Bool) {e p y z : X → Obj D}
    (u : Mark W τ e) (v : Mark W τ p) (a : Mark W τ y) (c : Mark W τ z) (k : ℕ) :
    Plain W τ (fun x => matchesSlot S F s (e x) (p x) (y x) (z x) k) := by
  refine Plain.forallPart false (Mark.const P.nums.omega) ?_
  intro Y υ π m i h
  refine Plain.forallPart false (Mark.const P.nums.omega) ?_
  intro Z κ σ n j l
  let o := m.trans n
  refine (coded_plain R A _ (location_pr s k) (o.pull u) (o.pull v) (n.pull h) l).imp
    ((coded_plain R A _ above_pr (o.pull v) l (o.pull v) l).and
      (Plain.forallPart false (Mark.const (P.base false)) ?_))
  intro J η δ r w b
  exact (P.plain false ((o.trans r).pull a) (r.pull l) b).imp (S.plain ((o.trans r).pull c) (r.pull l) b)

theorem matches_iff (S : Table T) (e p : M.N) :
    let H := matchesSlot S F s (natObj D e) (natObj D p) y z
    (H 0 ∧ H 1 ∧ H 2) ↔ Agree S F s e p y z := by
  intro H
  constructor
  · intro d k hk i hi a
    have h : H k := by
      rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
      · exact d.1
      · exact d.2.1
      exact d.2.2
    obtain ⟨m,q⟩ := h _ (nat_mem D i) _ (nat_mem D (dest R k e i))
      ((coded_iff R _ _ _ _ _).mpr ⟨hi,a,rfl⟩)
    exact ⟨(coded_iff R above _ _ _ _).mp m,q⟩
  intro d
  have h (k) (hk : k≤2) : H k := by
    intro i hi j hj b
    obtain ⟨i,rfl⟩ := (numbers _).mp hi
    obtain ⟨j,rfl⟩ := (numbers _).mp hj
    obtain ⟨m,a,rfl⟩ := (coded_iff R _ _ _ _ _).mp b
    exact ⟨(coded_iff R above _ _ _ _).mpr (d k hk i m a).1,(d k hk i m a).2⟩
  exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide)⟩

def source (s : Bool) : Four := fun r b k i p => Cursor r s b i k ∧ p = moved r s i k

def checked : Four := fun r n l p e => p < n ∧ Syntax r r.zero p ∧ R5TranslateLow.Fits r l e p

def output : Four := fun r p e u _ => u = code r e p

theorem checked_pr : Test checked := by
  have p := PR.id.right.left
  exact (p.lt PR.id.left.left).and ((pr_syntax PR.zero p).and
    (R5TranslateLow.pr_fits PR.id.left.right PR.id.right.right p))

theorem output_pr : Test output :=
  PR.id.right.left.eq (pr_code' PR.id.left.right PR.id.left.left)

theorem source_pr (s : Bool) : Test (source s) := by
  have b := PR.id.left.left
  have k := PR.id.left.right
  have i := PR.id.right.left
  have j := (b.lt k).neg.and (b.lt (R5TranslateRows.pr_add i k)).neg
  have h := (pr_trace s b).and ((pr_syntax PR.zero k).and j)
  refine (h.and (PR.id.right.right.eq (pr_moved s i k))).of_iff ?_
  intro N l z U r x
  exact ⟨fun ⟨⟨a,c,d,f⟩,e⟩ => ⟨⟨a,c,le_of_not_gt d,le_of_not_gt f⟩,e⟩,
    fun ⟨a,e⟩ => ⟨⟨a.ok,a.syn,not_lt.mpr a.inside,not_lt.mpr a.room⟩,e⟩⟩

def Good (S : Table T) (F : Bool → Obj D) (g : Obj D) (s : Bool) (b n l k : M.N) :=
  ∀ i, Cursor R s b i k → ∀ p, p = moved R s i k → ∀ e, checked R n l p e →
    ∀ y, mem y (Pool.domain F) → ∀ z, mem z S.a → Agree S F s e p y z →
      (Sat D S.g (code R e p) z ↔ Sat D g (code R e p) y)

theorem good_slice (P : Pool W B F) (wg : W.has g) (S : Table T) (s : Bool) (b n l : M.N) :
    Slice W (omegaObj D) (fun x => ∃ k, x = natObj D k ∧ Good S F g s b n l k) := by
  let Q := fun k => ∀ i, Here i → ∀ p, Here p → coded R (source s) (natObj D b) k i p →
    ∀ e, Here e → coded R checked (natObj D n) (natObj D l) p e →
    ∀ u, Here u → coded R output p e u u → ∀ y, mem y (Pool.domain F) → ∀ z, mem z S.a →
      (matchesSlot S F s e p y z 0 ∧ matchesSlot S F s e p y z 1 ∧ matchesSlot S F s e p y z 2) →
      (bit S.g u z ↔ bit g u y)
  have h : Plain W (OneArg D) Q := by
    have w := P.nums.omega
    have j (x) := Scope.down w (nat_mem D x)
    refine Plain.forallPart false (Mark.const w) ?_
    intro X τ π a i d
    refine Plain.forallPart false (Mark.const w) ?_
    intro Y υ σ f p t
    refine (coded_plain R A _ (source_pr s) (Mark.const (j b)) ((a.trans f).pull (Mark.id W))
      (f.pull d) t).imp (Plain.forallPart false (Mark.const w) ?_)
    intro Z κ ρ m e r
    refine (coded_plain R A _ checked_pr (Mark.const (j n)) (Mark.const (j l)) (m.pull t) r).imp
      (Plain.forallPart false (Mark.const w) ?_)
    intro U η δ v u c
    refine (coded_plain R A _ output_pr ((m.trans v).pull t) (v.pull r) c c).imp
      (Plain.forallPart false (Mark.const P.has) ?_)
    intro H ξ θ o y q
    refine Plain.forallPart false (Mark.const S.has) ?_
    intro J μ γ z' z h
    let a' := o.trans z'
    let b' := v.trans a'
    have d' := matches_plain P S s (b'.pull r) ((m.trans b').pull t) (z'.pull q) h
    exact ((d' 0).and ((d' 1).and (d' 2))).imp ((bit_plain (Mark.const S.truth) (a'.pull c) h).iff
      (bit_plain (Mark.const wg) (a'.pull c) (z'.pull q)))
  refine (h.fast.sep P.nums.omega).congr ?_
  intro x m
  obtain ⟨k,rfl⟩ := (numbers _).mp m
  constructor
  · intro a
    refine ⟨k,rfl,?_⟩
    intro i r p t e v y j z o d
    exact a _ (nat_mem D i) _ (nat_mem D p) ((coded_iff R _ _ _ _ _).mpr ⟨r,t⟩)
      _ (nat_mem D e) ((coded_iff R _ _ _ _ _).mpr v) _ (nat_mem D (code R e p))
      ((coded_iff R _ _ _ _ _).mpr rfl) y j z o ((matches_iff S _ _).mpr d)
  rintro ⟨k',t,a⟩ i hi p hp d e he v u hu c y j z o h
  obtain rfl := nat_inj D t
  obtain ⟨i,rfl⟩ := (numbers _).mp hi
  obtain ⟨p,rfl⟩ := (numbers _).mp hp
  obtain ⟨e,rfl⟩ := (numbers _).mp he
  obtain ⟨u,rfl⟩ := (numbers _).mp hu
  obtain ⟨r,t⟩ := (coded_iff R _ _ _ _ _).mp d
  obtain rfl := (coded_iff R _ _ _ _ _).mp c
  exact a i r p t e ((coded_iff R _ _ _ _ _).mp v) y j z o ((matches_iff S _ _).mp h)

end R5NewClock.Proof.Low.Small.Alignment
