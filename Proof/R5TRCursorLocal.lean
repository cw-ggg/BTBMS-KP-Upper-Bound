import R5TRCursorChoose
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
namespace R5TRCursor
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRHigher R5TRBooks
open R5TRAssembly R5TRHigher.Join
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {X : Type} {Γ : Ctx M X}
def Seen (A : Axis M) (r t : M.R) := r = t ∨ A.lt r t

theorem Seen.trans {A : Axis M} {r s t : M.R} (p : Paid A) (a : A.has r) (b : A.has s)
    (c : A.has t) (l : Seen A r s) (h : Seen A s t) : Seen A r t := by
  rcases l with rfl|l
  · exact h
  rcases h with rfl|h
  · exact .inr l
  exact .inr (p.order.trans _ _ _ a b c l h)
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {f : Frame path R} {facts : Facts M} {a : Start f facts}
namespace Setup
variable {n : ℕ} {s : Stage G} (d : Setup a n s) {x t : M.R} {j : M.N}

def allowed (t x : M.R) (j : M.N) := j < endAt f n x ∨ j < endAt f (n+1) x ∧
  Seen (a.segment n s) (tick G (d.word x j) true) t

theorem allowedLow {x t : X → M.R} {i : X → M.N} (v : Real Γ t) (h : Real Γ x) (p : Local.Num Γ i) :
    Simple Γ (fun z => d.allowed (t z) (x z) (i z)) := by
  have r := p.lt (endLow f n h)
  have k := p.lt (endLow f (n+1) h)
  rw [R.less] at r k
  have e : Real Γ (fun z => tick G (d.word (x z) (i z)) true) :=
    (Real.const _).pair G ((d.wordLow h p).pair G (Real.const _))
  exact r.or (k.and ((e.eq v).or (e.binary v d.cuts.lt)))

theorem firstMiss (t x : M.R) : ∃ i, ¬d.allowed t x i ∧ ∀ j, j < i → d.allowed t x j := by
  obtain ⟨i,z,y⟩ := leastNumber G (P:=fun j => ¬d.allowed t x j)
    (d.allowedLow (Real.const _) (Real.const _) (num (numId M))).neg
    ⟨endAt f (n+1) x,fun l => l.elim (not_lt.mpr (nextEnd facts _ _)) (fun h => lt_irrefl _ h.1)⟩
  rw [R.less] at y
  exact ⟨i,z,fun j h => not_not.mp (y j h)⟩

def read (t x : M.R) := (d.firstMiss t x).choose

theorem spec (t x : M.R) : ¬d.allowed t x (d.read t x) ∧ ∀ j, j < d.read t x → d.allowed t x j :=
  (d.firstMiss t x).choose_spec

def cursor : Cursor G where
  atCut := d.read
  low := by
    intro _ _ s x v h
    constructor
    intro _ Δ π r i j
    have l : Simple Δ (fun w => ¬d.allowed (s (π w)) (x (π w)) (i w) ∧ ∀ k, k < i w → d.allowed (s (π w)) (x (π w)) k) := by
      refine (d.allowedLow (v.comp r) (h.comp r) (num j)).neg.and (allN ?_)
      intro _ _ _ k _ t
      have b := (num t).lt (num (k.num j))
      rw [R.less] at b
      exact b.imp (d.allowedLow (v.comp (r.trans k)) (h.comp (r.trans k)) (num t))
    refine l.congr ?_
    intro w
    constructor
    · intro k
      exact le_antisymm (le_of_not_gt fun a => k.1 ((d.spec _ _).2 _ a))
        (le_of_not_gt fun a => (d.spec _ _).1 (k.2 _ a))
    intro e; rw [←e]; exact d.spec _ _

theorem bounds (t x : M.R) : endAt f n x ≤ d.read t x ∧ d.read t x ≤ endAt f (n+1) x := by
  have p := d.spec t x
  exact ⟨le_of_not_gt fun l => p.1 (.inl l), le_of_not_gt fun l =>
    (p.2 _ l).elim (not_lt.mpr (nextEnd facts _ _)) (fun h => lt_irrefl _ h.1)⟩

local notation "H" => Rows.colors (a.rows n s)
local notation "A" => sum G (Stage.colors s) H
local notation "W" => words G A
local notation "D" => a.segment n s
variable {d} (h : Tape a n s x (endAt f (n+1) x) (d.tape x))
include h

theorem event (l : endAt f n x ≤ j) (b : j < endAt f (n+1) x) :
    IsRight G (D) (tick G (d.word x j) true) := by
  obtain ⟨m,⟨k,e,g⟩,_⟩ := h.2 _ b l
  exact .atWord m ⟨_,_,e,g⟩

theorem rising (p : Paid (W)) {i : M.N} (lo : endAt f n x ≤ i) (l : i < j)
    (b : j < endAt f (n+1) x) : (W).lt (d.word x i) (d.word x j) := by
  let P := fun k => i < k → k < endAt f (n+1) x → (W).lt (d.word x i) (d.word x k)
  have defP : Simple (numCtx M) P := by
    have k := num (numId M)
    have z := (Local.Num.const i).lt k
    have y := k.lt (Local.Num.const (endAt f (n+1) x))
    rw [R.less] at z y
    exact z.imp (y.imp ((Real.const _).binary (d.wordLow (Real.const _) k) p.low.lt))
  suffices ∀ k, P k from this j l b
  apply G.induction defP
  · intro q
    rw [Ground.zero,f.p.zero,R.z] at q
    exact (not_lt.mpr (R.M.zero _) q).elim
  intro k ih z y
  have g := G.ar.lt_succ k
  rw [R.less] at g
  have kl := g.trans y
  have a' : i ≤ k := by rw [Ground.succ,f.p.succ,R.s] at z; exact R.M.lt_next_iff.mp z
  obtain ⟨m,_,_,_,t,r,_⟩ := h.2 _ y (lo.trans z.le)
  have e : (W).lt (d.word x k) (d.word x (G.succ k)) := ⟨t,r⟩
  rcases a'.eq_or_lt with rfl|lt
  · exact e
  exact p.order.trans _ _ _ (h.2 _ (lt.trans kl) lo).1 (h.2 _ kl (lo.trans lt.le)).1 m (ih lt kl) e

theorem stop : d.read (last G) x = endAt f (n+1) x := by
  apply le_antisymm (d.bounds _ _).2
  by_contra! b
  have c := h.2 _ b (d.bounds _ _).1
  obtain ⟨k,v,g⟩ := c.2.1
  exact (d.spec _ _).1 (.inr ⟨b,.inr (cross (L:=product G (R5TRClock.filter (W)
    (involves G H)) (R5TRClock.sides G)) ⟨_,_,rfl,⟨c.1,_,k,v,g⟩,.inr ⟨_,rfl,rfl⟩⟩ rfl)⟩)

theorem passed (p : Paid (W)) (q : Paid (D)) (ht : (D).has t)
    (lo : endAt f n x ≤ j) (hi : j < endAt f (n+1) x) :
    j < d.read t x ↔ Seen (D) (tick G (d.word x j) true) t := by
  refine ⟨fun l => ((d.spec _ _).2 _ l |>.resolve_left (not_lt.mpr lo)).2,fun v => ?_⟩
  by_contra! b
  apply (d.spec _ _).1
  refine .inr ⟨b.trans_lt hi,?_⟩
  rcases b.eq_or_lt with e|l
  · rwa [e]
  have low := (d.bounds t x).1
  have z := (event h low (l.trans hi)).adj.choose_spec.2.1
  have y := (event h lo hi).adj.choose_spec.2.1
  refine Seen.trans q z y ht (.inr ?_) v
  obtain ⟨m,⟨k,f,g⟩,_⟩ := h.2 _ (l.trans hi) low
  exact .inl ⟨⟨_,⟨_,_,rfl,⟨m,_,k,f,g⟩,.inr ⟨_,rfl,rfl⟩⟩,rfl⟩,
    .inr ⟨_,_,⟨_,_,_,_,rfl,rfl,.inl (rising h p low l hi)⟩,rfl,rfl⟩⟩
end Setup
end
end R5TRCursor
