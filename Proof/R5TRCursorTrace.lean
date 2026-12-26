import R5TRCursorBridge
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
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {f : Frame path R} {facts : Facts M} {a : Start f facts}
variable {n : ℕ} {s : Stage G} {u : Program.State a s} {d : Setup a n s} {c : Codes G}
  {x t : M.R} {r : Span a} {i j : M.N}

namespace Bridge
variable (b : Bridge u d r) (old : Tracks u.r s.colors n c) (p : Paid (a.rows n s).colors)
    (v : (program a).Trace n s u)
local notation "H" => Rows.colors (a.rows n s)
local notation "A" => sum G (Stage.colors s) H
local notation "D" => a.segment n s
local notation "W" => words G A

include b old p in
theorem current (h : Tape a n s x (endAt f (n+1) x) (d.tape x))
    (lo : endAt f n x ≤ j) (hi : j < endAt f (n+1) x) : Record r (A) (glue d c) x j := by
  obtain ⟨m,⟨k,z,e⟩,_⟩ := h.2 _ hi lo
  have f' : involves G (H) (d.word x j) := ⟨_,k,z,e⟩
  have q := Setup.event h lo hi
  constructor
  · rw [wordNew lo]; exact m
  · rw [b.axis,wordNew lo,rightNew f']; exact .later _ q
  · rw [wordNew lo,rightNew f']; exact boundaryTick _ _
  intro t ht y
  rw [wordNew lo,rightNew f',b.axis]
  rcases b.split ht with ⟨k,l,rfl⟩|⟨k,l,rfl⟩
  · rw [b.cutL]
    exact iff_of_false (not_lt.mpr ((old.range _ _ l ((b.domL _ _).mp y)).2.trans lo)) unseen
  rw [b.cutR,seenRight q.adj.choose_spec.2.1 l]
  exact Setup.passed h (wordsPaid _ _ (sumPaid _ _ _ u.paid p)) (cutsPaid _ _ _ a.w u.paid p) l lo hi

include b old p v in
theorem recorded (m : r.p.axis.has t) (y : r.p.XAt t x) (lo : limit R (col f x) ≤ j)
    (hi : j < r.p.cursor.atCut t x) : Record r (A) (glue d c) x j := by
  rcases b.split m with ⟨k,l,rfl⟩|⟨k,l,rfl⟩
  · have z := (b.domL _ _).mp y
    rw [b.cutL] at hi
    exact b.inherited (hi.trans_le (old.range _ _ l z).2) (old.record _ _ l z _ lo hi)
  have g := b.domR k x l y
  rcases lt_or_ge j (endAt f n x) with e|e
  · have z := (u.r.sound.prev _ u.r.lastAt.mem _ ((u.out x).mp g)).1
    exact b.inherited e (old.record _ _ u.r.lastAt.mem z j lo (by rwa [old.stop _ z]))
  rw [b.cutR] at hi
  exact b.current old p (d.loaded v g) e (hi.trans_le (d.bounds _ _).2)

include b old p v in
theorem different (m : r.p.axis.has t) (y : r.p.XAt t x) (lo : limit R (col f x) ≤ i)
    (l : i < j) (hi : j < r.p.cursor.atCut t x) : (glue d c).word x i ≠ (glue d c).word x j := by
  have prev {k} (mem : u.r.p.axis.has k) (z : u.r.p.XAt k x) (e : j < u.r.p.cursor.atCut k x) :
      (glue d c).word x i ≠ (glue d c).word x j := by
    have z' := e.trans_le (old.range _ _ mem z).2
    rw [wordOld (l.trans z'),wordOld z']
    exact fun q => old.different _ _ mem z _ _ lo l e (liftInj u.paid
      (old.record _ _ mem z _ lo (l.trans e)).valid (old.record _ _ mem z _ (lo.trans l.le) e).valid q)
  rcases b.split m with ⟨k,e,rfl⟩|⟨k,e,rfl⟩
  · rw [b.cutL] at hi; exact prev e ((b.domL _ _).mp y) hi
  have g := b.domR k x e y
  rw [b.cutR] at hi
  rcases lt_or_ge j (endAt f n x) with z|z
  · have a' := (u.r.sound.prev _ u.r.lastAt.mem _ ((u.out x).mp g)).1
    exact prev u.r.lastAt.mem a' (by rwa [old.stop _ a'])
  have l' := hi.trans_le (d.bounds _ _).2
  have tape := d.loaded v g
  obtain ⟨m',⟨u',b',c'⟩,_⟩ := tape.2 _ l' z
  rw [wordNew z]
  rcases lt_or_ge i (endAt f n x) with a'|a'
  · rw [wordOld a']
    exact fun eq => liftOld G (H) _ (eq.symm ▸ (show involves G (H) (d.word x j) from ⟨_,u',b',c'⟩))
  rw [wordNew a']
  have w := wordsPaid G _ (sumPaid G _ _ u.paid p)
  exact fun eq => w.order.irrefl _ m' (by
    have r' := Setup.rising tape w a' l l'
    rw [eq] at r'; exact r')

include b old p v in
theorem tracks : Tracks r (A) (n+1) (glue d c) := by
  refine ⟨?_,?_,fun _ _ m y _ => b.recorded old p v m y,
    fun _ _ m y _ _ => b.different old p v m y⟩
  · intro x y
    rw [b.top] at y ⊢
    rw [b.cutR]
    exact Setup.stop (d.loaded v (b.domR _ _ (.inr ⟨_,rfl,rfl⟩) y))
  intro t x m y
  rcases b.split m with ⟨k,h,rfl⟩|⟨k,h,rfl⟩
  · rw [b.cutL]
    exact (old.range _ _ h ((b.domL _ _).mp y)).imp_right (fun e => e.trans (nextEnd facts n x))
  rw [b.cutR]
  exact (d.bounds _ _).imp_left (fun e => (lowerEnd facts _ _).trans e)
end Bridge

theorem Made.tracks (v : Made a n s u c) : Tracks u.r s.colors n c := by
  induction v with
  | origin =>
    have base (k x) : (Program.State.zero a).r.p.cursor.atCut k x = limit R (col f x) := lastPos f x
    refine ⟨fun x _ => (base _ _).trans (endZero facts x).symm,
      fun t x _ _ => ⟨(base _ _).ge,(base _ _).trans_le (lowerEnd facts _ _)⟩,?_,?_⟩
    · intro t x _ _ j l e
      exact ((not_lt.mpr l) (e.trans_eq (base t x))).elim
    intro t x _ _ i j l k e
    exact ((not_lt.mpr l) ((k.trans e).trans_eq (base t x))).elim
  | @push n s u c v K p h ih => exact (bridge u K p h).tracks ih p v.trace

theorem Made.prefixes (v : Made a n s u c) (α : M.R) : u.r.Prefixes c α n := v.tracks.prefixes α
end
end R5TRCursor
