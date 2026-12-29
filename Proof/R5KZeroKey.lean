import OneYTruth.OmegaPTO

/-! Uniform finite keys. Only coordinates below the input length need agree. -/
set_option autoImplicit false
namespace R5KZero
open OmegaY OmegaY.PTO Fair Fair.Code Keys OneY.PairPTO
open scoped OmegaY.PTO.Fair.Code
variable {A B : Type} [Primcodable A] [Primcodable B] {K : A → ℕ}

theorem bounded {P : A → ℕ → Prop} (k : Primrec K)
    (h : PrimrecPred (fun z : ℕ × A => P z.2 z.1)) :
    PrimrecPred (fun a => ∀ i, i < K a → P a i) := by
  have t : PrimrecRel (fun i a => P a i) := h
  exact (t.forall_mem_list.comp (Primrec.list_range.comp k) Primrec.id).of_eq fun _ => by simp

def Coordinates (q : ∀ a, Key (K a) ℕ) : Prop :=
  ∃ f : A → ℕ → WithTop ℕ, Primrec₂ f ∧ ∀ a (i : Fin (K a)), f a i.val = q a i

namespace Coordinates
variable {q v : ∀ a, Key (K a) ℕ}

theorem pre (p : Coordinates q) {u : B → A} (h : Primrec u) :
    Coordinates (K:=K ∘ u) (fun b => q (u b)) := by
  obtain ⟨f,a,e⟩ := p
  exact ⟨fun b => f (u b),Primrec₂.mk (a.comp (h.comp Primrec.fst) Primrec.snd),fun _ => e _⟩

theorem packed {u : A → ℕ} (k : A → ℕ) (h : Primrec u) :
    Coordinates (K:=k) (fun a => unpack (k a) (u a)) :=
  ⟨fun a i => coord (Sparse.Least.entry (u a) i),Primrec₂.mk
    (primrec_coord.comp (entry_pr.comp (h.comp Primrec.fst) Primrec.snd)),fun _ _ => rfl⟩

theorem numeric {u : A → ℕ} (k : A → ℕ) (h : Primrec u) :
    Coordinates (K:=k) (fun a => Sentence.numericKey (k a) (u a)) :=
  ⟨fun a i => coord (Sentence.entry (u a) i),Primrec₂.mk
    (primrec_coord.comp (Sentence.entry_pr.comp (h.comp Primrec.fst) Primrec.snd)),fun _ _ => rfl⟩

theorem highKey (k : A → ℕ) : Coordinates (K:=k) (fun a => high (k a) ℕ) :=
  ⟨fun _ _ => ⊤,Primrec₂.mk (Primrec.const _),fun _ _ => rfl⟩

theorem map (p : Coordinates q) {u : A → ℕ → ℕ} (h : Primrec₂ u) :
    Coordinates (K:=K) (fun a => mapKey (u a) (q a)) := by
  obtain ⟨f,b,e⟩ := p
  refine ⟨fun a i => WithTop.map (u a) (f a i),?_,fun a i => by exact congrArg (WithTop.map (u a)) (e a i)⟩
  have w : Primrec (fun z : A × ℕ => (f z.1 z.2 : Option ℕ)) := b
  exact Primrec₂.mk (Primrec.option_map w
    (Primrec₂.mk (h.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)))

theorem equal (p : Coordinates q) (s : Coordinates v) (k : Primrec K) :
    PrimrecPred (fun a => q a = v a) := by
  obtain ⟨f,b,e⟩ := p
  obtain ⟨g,c,d⟩ := s
  apply (bounded (P:=fun a i => f a i = g a i) k
    (Primrec.eq.comp (b.comp Primrec.snd Primrec.fst) (c.comp Primrec.snd Primrec.fst))).of_eq
  intro a
  exact ⟨fun h => funext fun i => (e a i).symm.trans ((h _ i.isLt).trans (d a i)),
    fun h i l => (e a ⟨i,l⟩).trans ((congrFun h _).trans (d a ⟨i,l⟩).symm)⟩

theorem lt (p : Coordinates q) (s : Coordinates v) (k : Primrec K) :
    PrimrecPred (fun a => q a < v a) := by
  obtain ⟨f,b,e⟩ := p
  obtain ⟨g,c,d⟩ := s
  have t : PrimrecPred (fun z : ℕ × A => (∀ j, j < z.1 → f z.2 j = g z.2 j) ∧
      f z.2 z.1 < g z.2 z.1) := by
    refine PrimrecPred.and ?_ (top_lt.comp (b.comp Primrec.snd Primrec.fst)
      (c.comp Primrec.snd Primrec.fst))
    apply bounded Primrec.fst
    exact Primrec.eq.comp (b.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
      (c.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
  apply (bounded (P:=fun a i => ¬((∀ j, j < i → f a j = g a j) ∧ f a i < g a i)) k t.not).not.of_eq
  intro a
  push Not
  constructor
  · rintro ⟨i,l,h,u⟩
    refine ⟨⟨i,l⟩,fun j m => (e a j).symm.trans ((h _ m).trans (d a j)),?_⟩
    exact (e a ⟨i,l⟩).symm.trans_lt (u.trans_eq (d a ⟨i,l⟩))
  · rintro ⟨i,h,u⟩
    exact ⟨i.val,i.isLt,fun j l => (e a ⟨j,l.trans i.isLt⟩).trans
      ((h _ l).trans (d a ⟨j,l.trans i.isLt⟩).symm),(e a i).trans_lt (u.trans_eq (d a i).symm)⟩

theorem le (p : Coordinates q) (s : Coordinates v) (k : Primrec K) :
    PrimrecPred (fun a => q a ≤ v a) := (s.lt p k).not.of_eq fun _ => not_lt

theorem support (p : Coordinates q) (k : Primrec K) {n : A → ℕ} (h : Primrec n) :
    PrimrecPred (fun a => ∀ i (x : ℕ), q a i = ↑x → x < n a) := by
  obtain ⟨f,b,e⟩ := p
  have t := b.comp (Primrec.snd (α:=ℕ)) Primrec.fst
  apply (bounded (P:=fun a i => f a i = ⊤ ∨ read (f a i) < n a) k
    ((Primrec.eq.comp t (Primrec.const _)).or
      (Primrec.nat_lt.comp (read_pr.comp t) (h.comp Primrec.snd)))).of_eq
  intro a
  have w (i : Fin (K a)) : (f a i.val = ⊤ ∨ read (f a i.val) < n a) ↔
      ∀ x : ℕ, q a i = ↑x → x < n a := by
    rw [e];cases q a i <;> simp [Fair.Code.read];rfl
  exact ⟨fun l i => (w i).mp (l _ i.isLt),fun l i j => (w ⟨i,j⟩).mpr (l _)⟩

theorem fits (p : Coordinates q) (k : Primrec K) {x : A → ℕ} (hx : Primrec x) :
    PrimrecPred (fun a => Fits (q a) (x a)) := by
  have w := p.support k (Primrec.succ.comp hx)
  obtain ⟨f,b,e⟩ := p
  have t : PrimrecPred (fun a => ∀ i, i < K a → ∀ j, j < i → f a j ≤ f a i) := by
    apply bounded k
    apply bounded Primrec.fst
    have z := Primrec.snd.comp (Primrec.snd (α:=ℕ) (β:=ℕ × A))
    exact top_le.comp (b.comp z Primrec.fst) (b.comp z (Primrec.fst.comp Primrec.snd))
  apply (t.and w).of_eq
  intro a
  constructor
  · rintro ⟨m,h⟩
    refine ⟨fun i j l => ?_,fun i y g => Nat.le_of_lt_succ (h i y g)⟩
    change q a i ≤ q a j
    rw [← e a i,← e a j]
    rcases lt_or_eq_of_le l with l|rfl
    · exact m _ j.isLt _ l
    · exact le_rfl
  · rintro ⟨m,h⟩
    refine ⟨fun i d j l => ?_,fun i y g => Nat.lt_succ_of_le (h i y g)⟩
    exact (e a ⟨j,l.trans d⟩).trans_le ((m (show (⟨j,l.trans d⟩ : Fin (K a)) ≤ ⟨i,d⟩ from
      Nat.le_of_lt l)).trans_eq (e a ⟨i,d⟩).symm)
end Coordinates
end R5KZero
