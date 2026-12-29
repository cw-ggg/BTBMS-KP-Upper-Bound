import R5KSeedSourceUnion

/-! 对普通 BTBMS 全域同时选行。所有严格前段都有同码真源，整域可故意不可枚举。 -/
set_option autoImplicit false
noncomputable section
namespace R5KSeedSource
open OneY.PairPTO OneY.PairPTO.ACA OmegaY.PTO Gap R5KFullRoute Ordinal
open R5KFairOrdinary (ρ B seed source_iff)
open R5TRExtraComplete (globalWO)
open scoped Classical

abbrev rates (n : ℕ) := ρ (seed n)

theorem increasing : StrictMono rates := by
  letI := globalWO
  exact fun _ _ l => (typein_lt_typein _).mpr (R5AdmissibleDomain.seed_strict l)

theorem available (h : B ≤ κ) : Nonempty (Chain rates) := by
  letI := globalWO
  exact construct increasing fun n => (typein_lt_type _ (seed n)).trans_le h

structure Display where
  row : BTBMS.Std → ℕ
  inj : Function.Injective row
  edge : ∀ x y, standard lex (row x) (row y) ↔ BTBMS.Std.lt x y
  bad : ¬ REPred (Set.range row)
  prefixAt : BTBMS.Std → Declared.Order
  tree : ∀ x, SourceTree (prefixAt x)
  same : ∀ x, (prefixAt x).rel = lex
  size : ∀ x, (prefixAt x).otp = ρ x
  exact_rows : ∀ x i, inside (prefixAt x) i ↔ ∃ y, BTBMS.Std.lt y x ∧ row y = i

namespace Chain
variable (c : Chain rates)

theorem realize (x : BTBMS.Std) : ∃ i, c.At i (ρ x) := by
  letI := globalWO
  obtain ⟨n,l⟩ := R5AdmissibleDomain.cofinal x
  exact c.covers (n:=n) ((typein_lt_typein _).mpr l)

def row (x : BTBMS.Std) := (c.realize x).choose

theorem hit (x : BTBMS.Std) : c.At (c.row x) (ρ x) := (c.realize x).choose_spec

theorem edge (x y : BTBMS.Std) : standard lex (c.row x) (c.row y) ↔ BTBMS.Std.lt x y := by
  letI := globalWO
  exact (c.compare (c.hit x) (c.hit y)).2.trans (typein_lt_typein _)

theorem range_eq : Set.range c.row = c.union := by
  letI := globalWO
  funext i
  apply propext
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨n,y,e,_⟩ := c.hit x
    exact ⟨n,e ▸ y.property⟩
  rintro ⟨n,g⟩
  letI := (c.Q n).wo
  let y : Row (c.Q n) := ⟨i,g⟩
  have l : c.rank n y < rates n := (typein_lt_type _ y).trans_eq (c.atN n).size
  obtain ⟨x,e⟩ := typein_surj BTBMS.Std.lt (l.trans (typein_lt_type _ (seed n)))
  exact ⟨x,(c.compare (c.hit x) ⟨n,y,rfl,rfl⟩).1.mpr e⟩

theorem prefix_exists (x : BTBMS.Std) : ∃ P : Declared.Order, SourceTree P ∧ P.rel = lex ∧
    P.otp = ρ x ∧ ∀ i, inside P i ↔ ∃ y, BTBMS.Std.lt y x ∧ c.row y = i := by
  letI := globalWO
  obtain ⟨n,z,eq,e⟩ := c.hit x
  obtain ⟨P,u,s,t,w⟩ := R5KFairBoundary.cut (c.atN n).tree.1 z
  have same : (c.Q n).rel = lex := (c.atN n).same
  refine ⟨P,source s,u.trans same,t.trans e,?_⟩
  intro i
  have f : inside P i ↔ inside (c.Q n) i ∧ standard (c.Q n).rel i z.val := w i
  rw [f,same,eq]
  constructor
  · rintro ⟨v,l⟩
    obtain ⟨y,rfl⟩ := (show i ∈ Set.range c.row by rw [c.range_eq]; exact ⟨n,v⟩)
    exact ⟨y,(c.edge _ _).mp l,rfl⟩
  rintro ⟨y,l,rfl⟩
  have a := (c.located (c.hit x) n).mp (eq ▸ z.property)
  exact ⟨(c.located (c.hit y) n).mpr (((typein_lt_typein _).mpr l).trans a),(c.edge _ _).mpr l⟩

def display : Display := by
  letI := globalWO
  choose P p s t r using c.prefix_exists
  exact ⟨c.row,fun {x y} e => (typein_inj _).mp ((c.compare (c.hit x) (c.hit y)).1.mp e),
    c.edge,by rw [c.range_eq]; exact c.not_re,P,p,s,t,r⟩
end Chain

namespace Display
variable (d : Display) {x y : BTBMS.Std}

theorem slice (h : BTBMS.Std.lt x y) : Slice (d.prefixAt y) (d.prefixAt x) := by
  letI := globalWO
  refine ⟨(d.same x).trans (d.same y).symm,d.tree x,
    ⟨d.row x,(d.exact_rows y _).mpr ⟨x,h,rfl⟩⟩,?_⟩
  intro i
  rw [d.exact_rows,d.exact_rows,d.same]
  constructor
  · rintro ⟨z,l,rfl⟩
    exact ⟨⟨z,_root_.trans l h,rfl⟩,(d.edge _ _).mpr l⟩
  rintro ⟨⟨z,_,rfl⟩,l⟩
  exact ⟨z,(d.edge _ _).mp l,rfl⟩
end Display

/-- 任意一族同宿真截段的并域可判定。无须可计算地列出各段。 -/
theorem same_host {I : Type} {P : I → Declared.Order} {Q : Declared.Order}
    (h : ∀ n, Slice Q (P n)) : ComputablePred (fun i => ∃ n, inside (P n) i) := by
  letI := Q.wo
  let U := fun i => ∃ n, inside (P n) i
  have sub {i} : U i → inside Q i := by
    rintro ⟨n,g⟩
    obtain ⟨_,_,_,e⟩ := h n
    exact ((e i).mp g).1
  have early {x y : Row Q} (l : Prior Q x y) (v : U y.val) : U x.val := by
    obtain ⟨n,g⟩ := v
    obtain ⟨_,_,z,e⟩ := h n
    exact ⟨n,(e _).mpr ⟨x.property,show Prior Q x z from _root_.trans l (show Prior Q y z from ((e _).mp g).2)⟩⟩
  let S : Set (Row Q) := {x | ¬ U x.val}
  by_cases b : S.Nonempty
  · obtain ⟨z,m,r⟩ := Q.wo.wf.has_min S b
    have k : ComputablePred (fun i => Descent.restrict standard Q.dom Q.rel i z.val) :=
      Computable.computablePred (Q.edge_dec.decide.comp (Computable.id.pair (Computable.const z.val)))
    apply k.of_eq
    intro i
    constructor
    · rintro ⟨a,_,l⟩
      exact Classical.byContradiction (fun g => r ⟨i,a⟩ g l)
    intro v
    let y : Row Q := ⟨i,sub v⟩
    refine ⟨sub v,z.property,?_⟩
    by_contra u
    have e := Q.wo.trichotomous y z u (fun l => m (early l v))
    exact m (show U z.val by rw [← e]; exact v)
  exact Q.domain_dec.of_eq fun i => ⟨fun v => Classical.byContradiction (fun k => b ⟨⟨i,v⟩,k⟩),sub⟩

/-- 无条件实例，逐段都是有限序型。 -/
theorem finite_example : ∃ P : ℕ → Declared.Order,
    (∀ n, SourceTree (P n) ∧ (P n).rel = lex ∧ (P n).otp = n) ∧
    (∀ m n, m < n → Slice (P n) (P m)) ∧
    ¬ REPred (fun i => ∃ n, inside (P n) i) ∧ ¬ ∃ Q, ∀ n, Slice Q (P n) := by
  have inc : StrictMono (fun n : ℕ => (n : Ordinal.{0})) := fun _ _ h => Nat.cast_lt.mpr h
  obtain ⟨c⟩ := construct inc (fun n =>
    (natCast_lt_omega0 n).trans (R5KBandsAudit.large.trans R5KStrictFinal.strict))
  exact ⟨c.Q,fun n => ⟨(c.atN n).tree,(c.atN n).same,(c.atN n).size⟩,
    fun _ _ l => Piece.cut (c.later l.le) (inc l),c.not_re,
    fun ⟨_,h⟩ => c.not_re (same_host h).to_re⟩

namespace Display
variable (d : Display)

theorem fs {x y : BTBMS.Std} (h : R5AdmissibleDomain.genuine y.val x.val) :
    Slice (d.prefixAt x) (d.prefixAt y) ∧ standard lex (d.row y) (d.row x) := by
  obtain ⟨ne,n,g⟩ := h
  have v := BTBMS.Closure.std_inL x.property
  have t : BTBMS.Std.lt y x := BTBMS.Closure.expand_lt ne v.1 v.2.1 g
  exact ⟨d.slice t,(d.edge y x).mpr t⟩

theorem seed_range : (fun i => ∃ n : ℕ, inside (d.prefixAt (seed (n+4))) i) = Set.range d.row := by
  funext i
  apply propext
  constructor
  · rintro ⟨n,g⟩
    obtain ⟨x,_,e⟩ := (d.exact_rows _ _).mp g
    exact ⟨x,e⟩
  rintro ⟨x,rfl⟩
  obtain ⟨n,l⟩ := R5AdmissibleDomain.cofinal x
  exact ⟨n,(d.exact_rows _ _).mpr ⟨x,l.trans (R5AdmissibleDomain.seed_strict (by omega : n < n+4)),rfl⟩⟩

theorem impossible : ¬ ∃ Q, ∀ m : ℕ, 4 ≤ m → Slice Q (d.prefixAt (seed m)) := by
  rintro ⟨Q,h⟩
  have e := same_host (P:=fun n => d.prefixAt (seed (n+4))) (fun n => h (n+4) (by omega))
  rw [d.seed_range] at e
  exact d.bad e.to_re
end Display

theorem coherent (h : B ≤ κ) : Nonempty Display := (available h).map Chain.display

#print axioms coherent
#print axioms Display.slice
#print axioms Display.fs
#print axioms Display.impossible
#print axioms finite_example

open R5KFairOrdinary (o below addresses mass_lt)

/-- 否定严格下界时，所有种子可指定同一行作为同一临界截段的端点。 -/
theorem Display.shared (d : Display) : ∃ z : BTBMS.Std, Critical o (d.prefixAt z) ∧
    ∀ m : ℕ, 4 ≤ m → let Q := d.prefixAt (seed m)
      SourceTree Q ∧ Nonempty (Prior Q ≃r below m) ∧ ¬Handles Q ∧ (∀ n, ¬Erase Q n) ∧
      Slice Q (d.prefixAt z) ∧ inside Q (d.row z) := by
  letI := globalWO
  obtain ⟨_,b,g,c,l,r⟩ := addresses
  have t : ceiling o < ρ (seed 4) := (b.trans_eq g).trans_lt (c.trans l)
  obtain ⟨z,e⟩ := typein_surj BTBMS.Std.lt (t.trans r)
  refine ⟨z,critical (d.tree z) ((d.size z).trans e),?_⟩
  intro m hm
  let Q := d.prefixAt (seed m)
  letI := Q.wo
  have f : ρ (seed 4) ≤ ρ (seed m) := (typein_le_typein _).mpr
    (R5AdmissibleDomain.seed_strict.monotone hm).not_gt
  have u : ceiling o < Q.otp := (t.trans_le f).trans_eq (d.size _).symm
  have v : BTBMS.Std.lt z (seed m) := (typein_lt_typein _).mp (e.trans_lt (t.trans_le f))
  exact ⟨d.tree _,type_eq.mp ((d.size _).trans (type_subrel _ _).symm),
    fun a => (mass_lt.trans u).not_ge ((R5KFullRoute.exact o).mp a),
    fun n a => u.not_ge ((finite_iff o (d.tree _).1).mp ⟨n,a⟩).le,
    d.slice v,(d.exact_rows _ _).mpr ⟨z,v,rfl⟩⟩

#print axioms Display.shared

/-- 同一普通种子以下，首个极限有同码真源，逐个有限秩的指定真源仍可无法拼合。 -/
theorem local_limit : ∃ (w : BTBMS.Std) (y : ℕ → BTBMS.Std) (T : Declared.Order)
    (P : ℕ → Declared.Order), BTBMS.Std.lt w (seed 4) ∧ ρ w = omega0 ∧
    SourceTree T ∧ T.rel = lex ∧ T.otp = ρ w ∧
    (∀ n, BTBMS.Std.lt (y n) w ∧ ρ (y n) = n ∧ SourceTree (P n) ∧ (P n).rel = lex ∧
      (P n).otp = ρ (y n)) ∧ (∀ m n, m < n → Slice (P n) (P m)) ∧
    ¬ ∃ Q, ∀ n, Slice Q (P n) := by
  letI := globalWO
  obtain ⟨_,b,g,c,l,r⟩ := addresses
  have km : omega0 < κ := R5KBandsAudit.large.trans R5KStrictFinal.strict
  have low : omega0 < ρ (seed 4) := (le_add_self.trans (b.trans_eq g)).trans_lt (c.trans l)
  obtain ⟨w,e⟩ := typein_surj BTBMS.Std.lt (low.trans r)
  obtain ⟨T,_,s,j,t,_⟩ := fresh 0 km
  obtain ⟨P,p,u,_,q⟩ := finite_example
  choose y d using fun n => typein_surj BTBMS.Std.lt ((natCast_lt_omega0 n).trans (low.trans r))
  exact ⟨w,y,T,P,(typein_lt_typein _).mp (e.trans_lt low),e,s,j,t.trans e.symm,
    fun n => ⟨(typein_lt_typein _).mp (((d n).trans_lt (natCast_lt_omega0 n)).trans_eq e.symm),
      d n,(p n).1,(p n).2.1,(p n).2.2.trans (d n).symm⟩,u,q⟩

#print axioms local_limit
end R5KSeedSource
