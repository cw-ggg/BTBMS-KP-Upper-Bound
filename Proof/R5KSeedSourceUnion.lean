import R5KSeedSourceChain

/-! 每行在所有后续真源里秩不变，原行并域不是可枚举集。 -/
set_option autoImplicit false
noncomputable section
namespace R5KSeedSource
open OneY.PairPTO OneY.PairPTO.ACA OmegaY.PTO Gap R5KFullRoute Ordinal
open scoped Classical

variable {f : ℕ → Ordinal.{0}}
namespace Chain
variable (c : Chain f)

abbrev Q (n : ℕ) := (c.atN n).order
abbrev rank (n : ℕ) := @typein _ (Prior (c.Q n)) (c.Q n).wo

theorem later {m n : ℕ} (l : m ≤ n) : Piece.Extends (c.atN m) (c.atN n) := by
  induction l with
  | refl => exact ⟨le_rfl,fun _ _ => Iff.rfl⟩
  | step _ ih => exact ih.trans (c.more _)

def union (i : ℕ) := ∃ n, inside (c.Q n) i

theorem frozen (n i : ℕ) (l : i.unpair.1 < (c.atN n).cap) :
    c.union i ↔ inside (c.Q n) i := by
  refine ⟨?_,fun h => ⟨n,h⟩⟩
  rintro ⟨j,h⟩
  rcases le_total j n with e|e
  · exact ((c.later e).2 i ((c.atN j).bound _ h)).mp h
  exact ((c.later e).2 i l).mpr h

theorem escapes (n : ℕ) : ∃ i, ¬ (c.union i ↔ standard n i i) := by
  obtain ⟨i,b,k⟩ := c.diagonal n
  exact ⟨i,fun e => k ((c.frozen (n+1) i b).symm.trans e)⟩

theorem not_re : ¬ REPred c.union := by
  intro h
  obtain ⟨n,e⟩ := standard_names (fun i _ => c.union i) (h.comp Computable.fst)
  obtain ⟨i,k⟩ := c.escapes n
  exact k (by rw [e])

def At (i : ℕ) (α : Ordinal.{0}) := ∃ n, ∃ x : Row (c.Q n), x.val = i ∧ c.rank n x = α

variable {i j : ℕ} {α β : Ordinal.{0}} {m n : ℕ}

theorem persist (l : m ≤ n) (x : Row (c.Q m)) :
    c.rank n (Piece.includeRow (c.later l) x) = c.rank m x := by
  letI := (c.Q m).wo
  letI := (c.Q n).wo
  exact typein_apply (Piece.includeRow (c.later l)) x

theorem compare (x : c.At i α) (y : c.At j β) :
    (i = j ↔ α = β) ∧ (standard lex i j ↔ α < β) := by
  obtain ⟨a,u,rfl,rfl⟩ := x
  obtain ⟨b,v,rfl,rfl⟩ := y
  letI := (c.Q (max a b)).wo
  let p := Piece.includeRow (c.later (le_max_left a b)) u
  let q := Piece.includeRow (c.later (le_max_right a b)) v
  rw [← c.persist (le_max_left a b) u,← c.persist (le_max_right a b) v]
  change (p.val = q.val ↔ c.rank _ p = c.rank _ q) ∧
    (standard lex p.val q.val ↔ c.rank _ p < c.rank _ q)
  rw [← (c.atN (max a b)).same]
  exact ⟨Subtype.val_injective.eq_iff.trans (typein_inj _).symm,(typein_lt_typein (Prior (c.Q (max a b))) (a:=p) (b:=q)).symm⟩

theorem covers (h : α < f n) : ∃ i, c.At i α := by
  letI := (c.Q n).wo
  obtain ⟨x,e⟩ := typein_surj (Prior (c.Q n)) (h.trans_eq (c.atN n).size.symm)
  exact ⟨_,n,x,rfl,e⟩

theorem located (x : c.At i α) (n : ℕ) : inside (c.Q n) i ↔ α < f n := by
  letI := (c.Q n).wo
  constructor
  · intro h
    let y : Row (c.Q n) := ⟨i,h⟩
    have u : c.At i (c.rank n y) := ⟨_,y,rfl,rfl⟩
    exact ((c.compare x u).1.mp rfl).trans_lt ((typein_lt_type _ y).trans_eq (c.atN n).size)
  intro h
  obtain ⟨y,e⟩ := typein_surj (Prior (c.Q n)) (h.trans_eq (c.atN n).size.symm)
  have u : c.At y.val α := ⟨_,y,rfl,e⟩
  have same := (c.compare u x).1.mpr rfl
  exact same ▸ y.property
end Chain
end R5KSeedSource
