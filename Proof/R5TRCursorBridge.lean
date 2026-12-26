import R5TRCursorProgram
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
  {x t : M.R} {r : Span a}

structure Bridge (u : Program.State a s) (d : Setup a n s) (r : Span a) : Prop where
  axis : r.p.axis = sum G u.r.p.axis (a.segment n s)
  top : r.top = right G (last G)
  cutL : ∀ t x, r.p.cursor.atCut (left G t) x = u.r.p.cursor.atCut t x
  cutR : ∀ t x, r.p.cursor.atCut (right G t) x = d.read t x
  domL : ∀ t x, r.p.XAt (left G t) x ↔ u.r.p.XAt t x
  domR : ∀ t x, (a.segment n s).has t → r.p.XAt (right G t) x → G.edge (a.prev s) (last G) x

theorem bridge (u : Program.State a s) (K : M.F) (p : Paid (a.rows n s).colors)
    (h : Chart G ((program a).plan.clock n s) ((program a).plan.rule n s) K) :
    Bridge u (setup u.paid p) (u.push (program a) n K p h).r := by
  let d := (program a).slice n s (cutsPaid G _ _ a.w u.paid p)
  let v := d.page a K
  refine ⟨rfl,rfl,u.r.p.cutL v,?_,u.r.p.xLeft v,?_⟩
  · intro t x
    refine (u.r.p.cutR v t x).trans ?_
    change ((program a).cursor n s).atCut t x = _
    rw [programAt (setup u.paid p)]; rfl
  intro t x ht y
  exact (u.out x).mpr ((u.r.p.markL v _ _).mp
    (y.2 _ (lhs _ u.r.lastAt.mem) (cross u.r.lastAt.mem ht)))

theorem Bridge.split (b : Bridge u d r) (m : r.p.axis.has t) :
    (∃ z, u.r.p.axis.has z ∧ t = left G z) ∨ (∃ z, (a.segment n s).has z ∧ t = right G z) := by
  rw [b.axis] at m
  rcases m with ⟨z,l,rfl⟩|⟨z,l,rfl⟩
  · exact .inl ⟨z,l,rfl⟩
  exact .inr ⟨z,l,rfl⟩

structure Record (r : Span a) (A : Axis M) (c : Codes G) (x : M.R) (j : M.N) : Prop where
  valid : (words G A).has (c.word x j)
  event : IsRight G r.p.axis (c.right (c.word x j))
  named : c.boundary (c.right (c.word x j)) = c.word x j
  test : ∀ t, r.p.axis.has t → r.p.XAt t x →
    (j < r.p.cursor.atCut t x ↔ Seen r.p.axis (c.right (c.word x j)) t)

structure Tracks (r : Span a) (A : Axis M) (n : ℕ) (c : Codes G) : Prop where
  stop : ∀ x, r.p.XAt r.top x → r.p.cursor.atCut r.top x = endAt f n x
  range : ∀ t x, r.p.axis.has t → r.p.XAt t x →
    limit R (col f x) ≤ r.p.cursor.atCut t x ∧ r.p.cursor.atCut t x ≤ endAt f n x
  record : ∀ t x, r.p.axis.has t → r.p.XAt t x → ∀ j,
    limit R (col f x) ≤ j → j < r.p.cursor.atCut t x → Record r A c x j
  different : ∀ t x, r.p.axis.has t → r.p.XAt t x → ∀ i j,
    limit R (col f x) ≤ i → i < j → j < r.p.cursor.atCut t x → c.word x i ≠ c.word x j

theorem Tracks.prefixes {A : Axis M} (g : Tracks r A n c) (α : M.R) : r.Prefixes c α n := by
  refine ⟨g.stop,?_,g.different⟩
  intro t x ht v j
  constructor
  · intro l
    rcases lt_or_ge j (limit R (col f x)) with z|z
    · exact .inl z
    have b := g.record _ _ ht v j z l
    exact .inr ⟨z,b.event,b.named,(b.test t ht v).mp l,
      fun s h y => b.test s h ((r.dom c α _ _).mp y)⟩
  rintro (l|⟨_,w⟩)
  · exact l.trans_le (g.range t x ht v).1
  exact (w.test _ ht ((r.dom c α _ _).mpr v)).mpr w.covered

theorem lowerEnd (facts : Facts M) (n : ℕ) (x : M.R) : limit R (col f x) ≤ endAt f n x := by
  induction n with
  | zero => exact (endZero facts x).ge
  | succ n h => exact h.trans (nextEnd facts n x)

theorem Bridge.inherited (b : Bridge u d r) {j : M.N} (l : j < endAt f n x)
    (w : Record u.r s.colors c x j) :
    Record r (sum G s.colors (a.rows n s).colors) (glue d c) x j := by
  have mem := w.event.adj.choose_spec.2.1
  constructor
  · rw [wordOld l]; exact liftHas w.valid _
  · rw [b.axis,wordOld l,rightOld u.paid w.valid]; exact .earlier _ w.event
  · rw [wordOld l,rightOld u.paid w.valid]
    exact (boundaryL c _).trans (congrArg (liftWord G) w.named)
  intro t ht v
  rw [wordOld l,rightOld u.paid w.valid,b.axis]
  rcases b.split ht with ⟨k,h,rfl⟩|⟨k,h,rfl⟩
  · rw [b.cutL,seenLeft mem]; exact w.test _ h ((b.domL _ _).mp v)
  rw [b.cutR]
  exact iff_of_true (l.trans_le (d.bounds k x).1) (.inr (cross mem h))
end
end R5TRCursor
