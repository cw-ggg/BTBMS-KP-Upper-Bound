import R5KLowerRestartTogether

/-! Binding a whole supporting prefix, including invisible history labels.
An endpoint price moved left stays below the original control. -/
set_option autoImplicit false
namespace R5KLowerRestart
open BTBMS BTBMS.Scan

theorem rename_le {f g : ℕ → ℕ} (h : ∀ x, f x ≤ g x) (k : Key) : rename f k ≤ rename g k := by
  let X := Lex Label
  let K : Tree X := k
  let a : X → X := renameLabel f
  let b : X → X := renameLabel g
  have l (x : X) : a x ≤ b x := by
    rcases x with ⟨c,i⟩
    cases c with
    | true => exact le_rfl
    | false => exact Prod.Lex.le_iff.mpr (.inr ⟨rfl,h i⟩)
  have m (w : GAtom X) : GAtom.map a w ≤ GAtom.map b w := by
    refine Prod.Lex.le_iff.mpr (.inr ⟨rfl,Prod.Lex.le_iff.mpr (.inr ⟨rfl,?_⟩)⟩)
    change WithBot.map a (ofLex (ofLex w).2).2 ≤ WithBot.map b (ofLex (ofLex w).2).2
    cases (ofLex (ofLex w).2).2 with
    | bot => exact le_rfl
    | coe x => exact WithBot.coe_le_coe.mpr (l x)
  apply not_lt.mp
  rw [Key.lt_iff_keyCmp]
  change ¬ Tree.cmp compare (Tree.map b K) (Tree.map a K) = .lt
  rw [← gword_lt_iff]
  change ¬ gword (Tree.map b K) < gword (Tree.map a K)
  rw [gword_map,gword_map,not_lt]
  generalize gword (α := X) K = L
  induction L with
  | nil => exact le_rfl
  | cons w L ih =>
    rw [List.map_cons,List.map_cons]
    rcases (m w).lt_or_eq with l|e
    · exact le_of_lt (List.Lex.rel l)
    rw [e]; exact List.cons_le_cons _ ih

namespace Route
variable {P : Route} {x y z : P.Name} {q β : Cost P.Name}

theorem Edge.lt (h : P.Edge x y q) : x < y := by
  obtain ⟨_,_,_,_,r,rfl,rfl,_⟩ := h
  exact P.node_strict r.bounds.1 r.bounds.2

def Supports (P : Route) (q : Cost P.Name) (S : Finset P.Name) :=
  ∀ u v : P.Name → ℕ, (∀ x ∈ S, u x ≤ v x) → q u ≤ q v

theorem Edge.support (e : P.Edge x y q) : ∃ S, P.Supports q S ∧ ∀ z ∈ S, z ≤ x := by
  obtain ⟨s,i,j,p,h,rfl,rfl,rfl⟩ := e
  refine ⟨(Finset.range (i+1)).image (P.node s),?_,?_⟩
  · intro u v a
    let f (k : ℕ) := min (u (P.node s k)) (v (P.node s k))
    change rename (u ∘ P.node s) p.key ≤ rename (v ∘ P.node s) p.key
    rw [(Certificate.scope h.1).eq (f := u ∘ P.node s) (g := f) (fun k l => (min_eq_left
      (a _ (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr l,rfl⟩))).symm)]
    exact rename_le (fun _ => min_le_right ..) _
  intro z hz
  obtain ⟨k,m,rfl⟩ := Finset.mem_image.mp hz
  rcases (Nat.le_of_lt_succ (Finset.mem_range.mp m)).lt_or_eq with l|rfl
  · exact (P.node_strict l (h.bounds.1.trans h.bounds.2)).le
  exact le_rfl

theorem Supports.left {S : Finset P.Name} (h : P.Supports q S) (l : P.Cheaper q β)
    {f : P.Name → P.Name} (m : ∀ a ∈ S, f a ≤ a) : P.Cheaper (act f q) β := by
  obtain ⟨s,b⟩ := eventually_all (R := fun x t => x.born ≤ t ∧ (f x).born ≤ t) S.toList
    (fun x _ => ⟨x.born+(f x).born,fun _ h => ⟨by omega,by omega⟩⟩)
  obtain ⟨k,l⟩ := l
  refine ⟨s+k,?_⟩
  intro t ht
  apply lt_of_le_of_lt _ (l _ (by omega))
  apply h
  intro x hx
  obtain ⟨r,i⟩ := b t (by omega) x (Finset.mem_toList.mpr hx)
  exact not_lt.mp (mt (lt_at r i).mpr (m x hx).not_gt)

abbrev E (P : Route) (q : Cost P.Name) := Relation.TransGen (fun a b => P.Edge a b q)

theorem E.lt (h : P.E q x y) : x < y := by
  induction h with
  | single e => exact e.lt
  | tail _ e ih => exact ih.trans e.lt

theorem E.support (h : P.E q x y) : ∃ S, P.Supports q S ∧ ∀ z ∈ S, z ≤ x := by
  induction h with
  | single e => exact e.support
  | tail _ _ ih => exact ih

end Route
end R5KLowerRestart
