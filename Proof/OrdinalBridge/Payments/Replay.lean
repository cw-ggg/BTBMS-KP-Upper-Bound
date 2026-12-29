import OrdinalBridge.Payments.Incoming

set_option autoImplicit false
namespace WeakRelay.LinkFair.Incoming
open OmegaY YNext.TreeBook
open Projection (Walk text cost work read)
noncomputable section
open scoped Classical
variable {E K n m c j x y u r d i v : ℕ} {F G H : Frame} {s a : Row}
  {L M : List ℕ} {z w : ℕ → List ℕ}

def price (K E : ℕ) (F : Frame) (x : ℕ) (s : Row) := E * (K+1) + load K F x s

theorem price_move (E : ℕ) (p : Push F K c a j) (l : x<F.width) (s : Row) :
    price K E (extend F c a j) x (move F c a j x s) ≤ price K E F x s :=
  Nat.add_le_add_left (load_move p l s) _

theorem price_fresh (E : ℕ) (p : Push F K c a j) (b : Branch F c a x) :
    price K E (extend F c a j) x a < price K E F x a := Nat.add_lt_add_left (load_fresh p b) _

theorem price_residue (E : ℕ) (o : Sound F K) (l : x<F.width) (t : Adj F x s d) :
    price K E F x s % (K+1) = d := by rw [price,Nat.mul_add_mod_self_right,residue o l t]

/-- A physical letter v may have excess capacity. Its last digit always names
exactly the logical jump. No skipped letters or relabelling of old slots. -/
inductive Column (F : Frame) (K E x : ℕ) : Row → List ℕ → Prop where
  | done : Column F K E x F.limit []
  | more {s : Row} {v d : ℕ} {L : List ℕ} : Adj F x s d → price K E F x s ≤ v →
      v % (K+1) = d → Column F K E x (s.bump d) L → Column F K E x s (v::L)

def Grid (F : Frame) (K E : ℕ) (z : ℕ → List ℕ) := ∀ x, x<F.width → Column F K E x 1 (z x)

def decode (K : ℕ) (L : List ℕ) := L.map (· % (K+1))

theorem Column.walk (t : Column F K E x s L) : Walk F x s (decode K L) := by
  induction t with
  | done => exact .done
  | more a _ e _ ih => rw [decode,List.map_cons,e]; exact .more a ih

theorem Grid.leaves (g : Grid F K E z) (o : F.Ordered) (l : x<F.width) :
    s ∈ read 1 (decode K (z x)) ↔ In F x s := by
  rw [(g x l).walk.contains o l]
  exact ⟨And.right,fun h => ⟨o.positive l h,h⟩⟩

local notation "G₀" => extend F c a j
local notation "M₀" => move F c a j
local notation "B₀" => Branch F c a

theorem Column.right (t : Column F K E x s L) (p : Push F K c a j) (l : x<F.width) (b : a≤s) :
    Column G₀ K E x (M₀ x s) L := by
  induction t with
  | done => rw [Push.unchanged p.cap];exact .done
  | @more s v d L q h e _ ih =>
    apply Column.more (p.adjacent q) ((price_move E p l _).trans h) e
    rw [←Push.new_bump b]
    exact ih (b.trans (Row.lt_bump _ _).le)

theorem Column.static (t : Column F K E x s L) (p : Push F K c a j) (l : x<F.width) (b : ¬B₀ x) :
    Column G₀ K E x s L := by
  induction t with
  | done => exact .done
  | @more s v d L q h e _ ih =>
    have a := p.adjacent q
    have w := price_move E p l s
    rw [Push.keep b] at a w
    exact .more a (w.trans h) e ih

/-- The new pair is inserted exactly before the right copy of a. -/
theorem Column.insert (t : Column F K E x s L) (p : Push F K c a j) (b : B₀ x) (h : s≤a) :
    ∃ A v B, L=A++v::B ∧ price K E G₀ x a < v ∧
      Column G₀ K E x s (A++price K E G₀ x a::v::B) := by
  obtain ⟨l,f⟩ := p.valid b
  induction t with
  | done => exact ((p.base.bounded l f).not_ge h).elim
  | @more s v d L q m e t ih =>
    rcases h.eq_or_lt with rfl|h
    · refine ⟨[],v,L,rfl,(price_fresh E p b).trans_le m,
        .more (p.fresh b) le_rfl (price_residue E p.sound l (p.fresh b)) ?_⟩
      have w := (Column.more q m e t).right p l le_rfl
      rw [Push.act b,skip_at] at w
      exact w
    obtain ⟨A,u,B,rfl,g,y⟩ := ih (q.stop f h)
    have o := p.adjacent q
    have w := price_move E p l s
    rw [Push.before h] at o w
    exact ⟨v::A,u,B,rfl,g,.more o (w.trans m) e y⟩

theorem update (t : Grid F K E z) (p : Push F K c a j) :
    ∃ w, Grid G₀ K E w ∧ (∀ x, x<F.width → ¬B₀ x → w x=z x) ∧
      (∀ x, B₀ x → ∃ A v B, z x=A++v::B ∧ w x=A++price K E G₀ x a::v::B ∧ price K E G₀ x a < v) := by
  have step (x : ℕ) : ∃ L, (x<F.width → Column G₀ K E x 1 L) ∧ (¬B₀ x → L=z x) ∧
      (B₀ x → ∃ A v B, z x=A++v::B ∧ L=A++price K E G₀ x a::v::B ∧ price K E G₀ x a < v) := by
    by_cases b : B₀ x
    · obtain ⟨A,v,B,e,h,u⟩ := (t x (p.valid b).1).insert p b (p.base.positive p.source p.room.leaf)
      exact ⟨_,fun _ => u,fun f => (f b).elim,fun _ => ⟨_,_,_,e,rfl,h⟩⟩
    exact ⟨_,fun l => (t x l).static p l b,fun _ => rfl,fun q => (b q).elim⟩
  choose w a b c using step
  exact ⟨w,a,fun x _ => b x,c⟩

theorem pay (t : Grid F K E z) (p : Push F K c a j) :
    ∃ w, Grid G₀ K E w ∧ (∀ x, x<c → w x=z x) ∧
      ∀ m, m≤F.width → Edits (text z m) (text w m) (cost F c a m) := by
  obtain ⟨w,g,u,f⟩ := update t p
  refine ⟨w,g,fun _ h => u _ (h.trans p.source) (p.out h),?_⟩
  intro m
  induction m with
  | zero => intro; simp [text,cost];exact .nil
  | succ m ih =>
    intro l
    have r : Edits (z m) (w m) (if B₀ m then 1 else 0) := by
      split
      · rename_i b
        obtain ⟨A,v,B,e,q,k⟩ := f m b
        rw [e,q]
        cases v with
        | zero => omega
        | succ v => exact .one (Nat.le_of_lt_succ k)
      rename_i b
      rw [u m l b];exact .nil
    rw [text,text,List.range_succ,List.flatMap_append,List.flatMap_append,
      List.flatMap_singleton,List.flatMap_singleton,cost,Finset.sum_range_succ]
    exact .join ((ih (Nat.le_of_succ_le l)).suffix (z m)) (Projection.prepend r (text w m))

variable {X Y Z : IBLP.Diagram}

/-- The diagram and its complete list of physical columns at every boundary. -/
inductive Trace (E : ℕ) : {F G : Frame} → YNext.TreeBook.Edits K n F G →
    IBLP.Diagram → (ℕ → List ℕ) → IBLP.Diagram → (ℕ → List ℕ) → Prop where
  | refl {F : Frame} {X : IBLP.Diagram} {z : ℕ → List ℕ} (s : Sound F K) :
      Trace E (.refl s) X z X z
  | step {F : Frame} {c j : ℕ} {a : Row} {X Y : IBLP.Diagram} {z w : ℕ → List ℕ} {i : ℕ}
      (l : n≤c) (p : Push F K c a j) : Grid F K E z → Grid (extend F c a j) K E w →
      Board X (text z F.width) (cost F c a F.width+i) → Board Y (text w F.width) i →
      Runs X Y (cost F c a F.width) → Trace E (.step l p) X z Y w
  | join {F G H : Frame} {e : YNext.TreeBook.Edits K n F G} {f : YNext.TreeBook.Edits K n G H}
      {X Y Z : IBLP.Diagram} {z w u : ℕ → List ℕ} :
      Trace E e X z Y w → Trace E f Y w Z u → Trace E (.thenDo e f) X z Z u

theorem Trace.runs {e : YNext.TreeBook.Edits K n F G} (h : Trace E e X z Y w) :
    Runs X Y (work e) := by
  induction h with
  | refl => exact .nil
  | step _ _ _ _ _ _ t => exact t
  | join _ _ a b => exact .join a b

theorem replay (e : YNext.TreeBook.Edits K n F G) (f : Grid F K E z)
    (s : IBLP.Path IBLP.D X) (v : Board X (text z F.width) (work e+m)) :
    ∃ Y w, Trace E e X z Y w ∧ Grid G K E w ∧ Board Y (text w G.width) m ∧ ∀ x, x<n → w x=z x := by
  induction e generalizing X z m with
  | refl p => rw [work,Nat.zero_add] at v;exact ⟨X,z,.refl p,f,v,fun _ _ => rfl⟩
  | step l p =>
    obtain ⟨w,g,b,q⟩ := pay f p
    obtain ⟨Y,u,y⟩ := (q _ le_rfl).play s v
    exact ⟨Y,w,.step l p f g v y u,g,y,fun _ h => b _ (h.trans_le l)⟩
  | thenDo e g a b =>
    rw [work,Nat.add_assoc] at v
    obtain ⟨Y,w,t,k,d,h⟩ := a f s v
    obtain ⟨Z,w',t',k',d',h'⟩ := b k (s.trans t.runs.path) d
    exact ⟨Z,w',.join t t',k',d',fun x l => (h' x l).trans (h x l)⟩

#print axioms Grid.leaves
#print axioms Column.insert
#print axioms update
#print axioms pay
#print axioms Trace.runs
#print axioms replay
end
end WeakRelay.LinkFair.Incoming
