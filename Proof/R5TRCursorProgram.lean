import R5TRCursorLift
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
variable {A B : Axis M} {i j x : M.R}

theorem seenLeft (h : A.has i) : Seen (sum G A B) (left G i) (left G j) ↔ Seen A i j :=
  ⟨fun v => v.imp (fun e => (G.pair_eq e).2) unlow,
   fun v => v.imp (congrArg (left G)) (R5TRHigher.Join.low B h)⟩

theorem seenRight (h : B.has i) (k : B.has j) :
    Seen (sum G A B) (right G i) (right G j) ↔ Seen B i j :=
  ⟨fun v => v.imp (fun e => (G.pair_eq e).2) unhigh,
   fun v => v.imp (congrArg (right G)) (high A h k)⟩

theorem unseen : ¬ Seen (sum G A B) (right G i) (left G j) :=
  fun v => v.elim (Ne.symm (apart _ _)) back

open scoped Classical in
def joinBoundary (c : Codes G) (t : M.R) :=
  if G.col t G.zero = G.numeral G.zero then liftWord G (c.boundary (G.col t G.one))
  else G.col (G.col (G.col t G.one) G.one) G.zero

theorem boundaryL (c : Codes G) (t : M.R) : joinBoundary c (left G t) = liftWord G (c.boundary t) := by
  rw [joinBoundary,left,(R5TRBooks.sides G _ _).1,if_pos rfl,(R5TRBooks.sides G _ _).2]

theorem boundaryR (c : Codes G) (t : M.R) : joinBoundary c (right G t) = G.col (G.col t G.one) G.zero := by
  rw [joinBoundary,right,(R5TRBooks.sides G _ _).1,if_neg (fun e => G.ar.succ_ne _ (G.numeral_inj e)),
    (R5TRBooks.sides G _ _).2]

theorem boundaryTick (c : Codes G) (w : M.R) : joinBoundary c (right G (tick G w true)) = w := by
  rw [boundaryR,tick,left,(R5TRBooks.sides G _ _).2,(R5TRBooks.sides G _ _).1]
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {f : Frame path R} {facts : Facts M} {a : Start f facts}
variable {n : ℕ} {s : Stage G} {u : Program.State a s} {d : Setup a n s} {c : Codes G}

open scoped Classical in
def program (a : Start f facts) : Program a where
  cursor n s := if h : Setup a n s then h.cursor else
    ⟨fun _ x => endAt f n x,fun _ v => endLow f n v⟩

theorem programAt (d : Setup a n s) : (program a).cursor n s = d.cursor := by
  simp only [program,dif_pos d]

open scoped Classical in
def colour (a : Start f facts) (n : ℕ) (x : M.R) (j : M.N) :=
  if h : ∃ y, Pigment a n x j y then right G h.choose else stop G

theorem colourAt {i b j k H : M.N} {z : M.R}
    (e : x = name G i b (limit R (col f x)) z) (v : f.At i b j k H) :
    colour a n x j = right G (dye G n ((readings path).level H) (Span.key a x j)) := by
  have h : ∃ y, Pigment a n x j y := ⟨_,(pigmentAt e v).mpr rfl⟩
  rw [colour,dif_pos h,(pigmentAt e v).mp h.choose_spec]

def initial (a : Start f facts) : Codes G :=
  ⟨fun _ _ => blank G,fun _ => blank G,fun _ => G.numeral G.zero,colour a 0⟩

open scoped Classical in
def glue (d : Setup a n s) (c : Codes G) : Codes G where
  word x j := if j < endAt f n x then liftWord G (c.word x j) else d.word x j
  boundary := joinBoundary c
  right w := if involves G (a.rows n s).colors w then right G (tick G w true)
    else left G (c.right (unlift G s.colors w))
  colour := colour a (n+1)

theorem rightOld (p : Paid s.colors) (h : (words G s.colors).has x) :
    (glue d c).right (liftWord G x) = left G (c.right x) := by
  simp only [glue,if_neg (liftOld _ _ _),unliftAt p h]

theorem rightNew (h : involves G (a.rows n s).colors x) :
    (glue d c).right x = right G (tick G x true) := by simp only [glue,if_pos h]

theorem wordOld {j : M.N} (l : j < endAt f n x) :
    (glue d c).word x j = liftWord G (c.word x j) := by simp only [glue,if_pos l]

theorem wordNew {j : M.N} (l : endAt f n x ≤ j) :
    (glue d c).word x j = d.word x j := by simp only [glue,if_neg (not_lt.mpr l)]

inductive Made (a : Start f facts) : ∀ _ : ℕ, ∀ s : Stage G, Program.State a s → Codes G → Prop where
  | origin : Made a 0 (base G) (Program.State.zero a) (initial a)
  | push {n : ℕ} {s : Stage G} {u : Program.State a s} {c : Codes G} (v : Made a n s u c) (K : M.F) (p : Paid (a.rows n s).colors)
      (h : Chart G ((program a).plan.clock n s) ((program a).plan.rule n s) K) :
      Made a (n+1) _ (u.push (program a) n K p h) (glue (setup u.paid p) c)

theorem Made.trace (v : Made a n s u c) : (program a).Trace n s u := by
  induction v with
  | origin => exact .origin
  | push _ K p h ih => exact .push ih K p h

theorem made (v : (program a).Trace n s u) : ∃ c, Made a n s u c := by
  induction v with
  | origin => exact ⟨_,.origin⟩
  | push _ K p h ih => obtain ⟨_,t⟩ := ih; exact ⟨_,.push t K p h⟩

theorem Made.colour (v : Made a n s u c) : c.colour = R5TRCursor.colour a n := by cases v <;> rfl
end
end R5TRCursor
