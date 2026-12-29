import R5KBandsIterateInterval

/-! 一次降根同时搬运旧点、真边、低价终端和任意指定的有限混合键表。 -/
set_option autoImplicit false
noncomputable section
namespace R5KBandsIterate
open R5KLowerRestart R5KLowerRestart.FairRun OmegaY.PTO OmegaY.Keys R5KFullRoute Ordinal
open R5KPriceRanks.Moving (C val)
open R5KLowerGap (J prices)

abbrev charge (k : ℕ) (s : C) := R5KPriceRanks.Moving.fee (k+1) (axis 0 s)

def Anchor (k : ℕ) (t p E : C) := t ≤ p ∧ FairRun.route.Edge (val p) (val E) (charge k t)

structure Book where
  points : List X
  inside : List FairRun.route.Triple
  ends : List FairRun.route.Pair

def Book.move (B : Book) (g : X → X) : Book :=
  ⟨B.points.map g,B.inside.map (fun e => (g e.1,g e.2.1,Route.act g e.2.2)),
    B.ends.map (fun e => (g e.1,Route.act g e.2))⟩

structure Book.Valid (B : Book) (E : C) : Prop where
  points : ∀ z ∈ B.points, z < val E
  inside : ∀ e ∈ B.inside, FairRun.route.Edge e.1 e.2.1 e.2.2 ∧ e.2.1 < val E
  ends : ∀ e ∈ B.ends, FairRun.route.Edge e.1 (val E) e.2 ∧ ∀ v, e.2 v < J 3

variable {k n : ℕ} {s t p E : C} {u : Fin n → C} {c : Fin n} {B : Book}

theorem cheap {q : Route.Cost X} (a : ∀ v, q v < J 3) :
    FairRun.route.Cheaper q (charge k t) :=
  ⟨0,fun _ _ => (a _).trans_le ((prices.monotone (by omega : 3 ≤ 1+2*(k+1))).trans
    (R5KPriceRanks.Moving.floor _ _ _))⟩

theorem charge_fixed (g : X → X) (a : g (val s) = val s) :
    Route.act g (charge k s) = charge k s := by
  let v := fun _ : Fin 1 => s
  have e := R5KPriceRanks.Moving.natural v v g (fun _ => a) (k+1) (axisTerm 0 0)
  rw [axis_eq] at e; exact e

variable {I : Type} (K : I → ℕ) (r : ℕ)

structure Transfer (u v : Fin n → C) (c : Fin n) (E : C) (B : Book) (g : X → X) : Prop where
  mono : StrictMono v
  below : ∀ a, v a < u c
  fixed : ∀ a, a < c → v a = u a
  same : ∀ a, val (v a) = g (val (u a))
  old : FairRun.route.Reflected (val (u c)) (val E) B.points B.inside B.ends g
  valid : (B.move g).Valid (u c)
  internal : ∀ i j (q : Template (K i) n) a b, Rel r j (eval q u) (u a) (u b) →
    Rel r j (eval q v) (v a) (v b)
  terminal : ∀ i j (q : Template (K i) n) a, Rel r j (eval q u) (u a) E →
    Rel r j (eval q v) (v a) (u c)

variable [Fintype I]
theorem carry (h : Anchor k t (u c) E) (l : s < t) (m : StrictMono u)
    (a : ∀ i, u i < E) (d : B.Valid E) :
    ∃ v g, Anchor k s (v c) (u c) ∧ Transfer K r u v c E B g := by
  have sp := l.trans_le h.1
  have ch : FairRun.route.Cheaper (charge k s) (charge k t) :=
    R5KPriceRanks.Moving.cheaper (.inr ⟨rfl,headKey_lt l _ _⟩)
  have e := h.2.lower fair (R5KPriceRanks.Moving.legal ((axis_fits _ _ _).mpr sp.le)) ch
  let old := val s :: val (u c) :: B.points ++ B.inside.map (fun z => z.2.1)
  have low : ∀ x ∈ old, x < val E := by
    refine List.forall_mem_cons.mpr ⟨sp.trans (a c),List.forall_mem_cons.mpr ⟨a c,?_⟩⟩
    intro x b
    rcases List.mem_append.mp b with z|z
    · exact d.points x z
    obtain ⟨i,w,rfl⟩ := List.mem_map.mp z
    exact (d.inside _ w).2
  obtain ⟨v,g,b,lo,f,same,z,int,last⟩ := together u c m a h.2 K r old low _ d.inside
    ((val (u c),charge k s)::B.ends) (List.forall_mem_cons.mpr
      ⟨⟨e,ch⟩,fun x w => ⟨(d.ends _ w).1,cheap (d.ends _ w).2⟩⟩)
  have fix := z.fixed (val s) List.mem_cons_self sp
  have upper : s < v c := by
    change val s < val (v c)
    rw [same,← fix]
    exact z.mono _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self) sp
  have mem (x) (w : x ∈ B.points) : x ∈ old := List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_append_left _ w))
  refine ⟨v,g,⟨upper.le,?_⟩,b,lo,f,same,?_,?_,int,?_⟩
  · rw [same,← charge_fixed (k:=k) g fix]; exact z.terminal _ List.mem_cons_self
  · exact ⟨fun x i y j => z.mono x (mem x i) y (mem y j),fun x i => z.below x (mem x i),
      fun x i => z.fixed x (mem x i),fun x i => z.left x (mem x i),z.edges,
      fun x i => z.terminal x (List.mem_cons_of_mem _ i)⟩
  · constructor
    · intro x w; obtain ⟨y,i,rfl⟩ := List.mem_map.mp w; exact z.below _ (mem y i)
    · intro x w; obtain ⟨y,i,rfl⟩ := List.mem_map.mp w
      exact ⟨z.edges _ i,z.below _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_map_of_mem (f:=fun v : FairRun.route.Triple => v.2.1) i))))⟩
    intro x w; obtain ⟨y,i,rfl⟩ := List.mem_map.mp w
    exact ⟨z.terminal _ (List.mem_cons_of_mem _ i),fun _ => (d.ends _ i).2 _⟩
  exact fun i j q a => last i j q a (cheap fun _ => (roof _ _ _).trans (prices (by decide)))

inductive Trail (K : I → ℕ) (r : ℕ) (k : ℕ) (c : Fin n) : C → (Fin n → C) → C → Book → List C → Prop where
  | done {t E : C} {u : Fin n → C} {B : Book} : Anchor k t (u c) E → B.Valid E → Trail K r k c t u E B []
  | step {t s E : C} {u v : Fin n → C} {B : Book} {L : List C} {g : X → X} : Anchor k t (u c) E → s < t → Transfer K r u v c E B g →
      Trail K r k c s v (u c) (B.move g) L → Trail K r k c t u E B (s::L)

theorem series (h : Anchor k t (u c) E) (m : StrictMono u) (a : ∀ i, u i < E)
    (d : B.Valid E) (L : List C) (ordered : (t::L).Pairwise (· > ·)) :
    Trail K r k c t u E B L := by
  induction L generalizing t u E B with
  | nil => exact .done h d
  | cons s L ih =>
    obtain ⟨b,f⟩ := List.pairwise_cons.mp ordered
    have l : s < t := b s List.mem_cons_self
    obtain ⟨v,g,q,z⟩ := carry K r h l m a d
    exact .step h l z (ih q z.mono z.below z.valid f)

theorem Anchor.drop {z : C} (h : Anchor k t p E) (l : s < t) (a : z < p) :
    ∃ x < p, Anchor k s x p ∧ z < x := by
  let u := fun _ : Fin 1 => p
  let B : Book := ⟨[val z,val p],[],[]⟩
  have d : B.Valid E := ⟨by simp only [B,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true]; exact ⟨lt_trans (show val z < val p from a) h.2.lt,h.2.lt⟩,
    by simp [B],by simp [B]⟩
  obtain ⟨v,g,q,f⟩ := carry (u:=u) (c:=0) (fun _ : Unit => 1) 1 h l
    (fun a b i => (i.ne (Subsingleton.elim _ _)).elim) (fun _ => h.2.lt) d
  refine ⟨v 0,f.below 0,q,?_⟩
  change val z < val (v 0)
  rw [f.same,← f.old.fixed (val z) List.mem_cons_self a]
  exact f.old.mono _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self) a
end R5KBandsIterate
