import R5TRBooksCursor
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRBooks
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback
noncomputable section
open R5TRPropagate R5WCode R5TRFibres
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {G : Ground M} (W : Window G) (F : M.F)
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} (f : Frame path R) (facts : Facts M) {X : Type} {Γ : Ctx M X}

def absent (G : Ground M) := free G (G.numeral G.one)

def nilAxis (G : Ground M) : Axis M :=
  ⟨fun x => x = absent G,fun x y => x ≠ x ∧ y = y⟩

def names := append (nilAxis G) (axis W)

omit [LinearOrder M.N] [Zero M.N] in
theorem notAbsent {b : M.R} (h : (axis W).has b) : b ≠ absent G := by
  rcases h with ⟨u,v,rfl⟩ | ⟨u,_,rfl⟩
  · change u = G.numeral G.zero at v
    subst u
    exact fun e => G.ar.succ_ne _ (G.numeral_inj (G.pair_eq e.symm).2)
  exact fun e => G.ar.succ_ne _ (G.numeral_inj (G.pair_eq e).1)

omit [LinearOrder M.N] [Zero M.N] in
theorem namesPaid : Paid (names W) := by
  apply appendPaid _ _ _ (axisPaid W) (fun _ a b => notAbsent W b a)
  refine ⟨⟨fun t => Simple.eqR t (Term.const _),fun t u =>
    (Simple.eqR t t).neg.and (Simple.eqR u u)⟩,?_,?_⟩
  · exact ⟨fun _ _ h => h.1 rfl,fun _ _ _ _ _ _ h => (h.1 rfl).elim,
      fun _ _ a b => .inr (.inl (Eq.trans a (Eq.symm b)))⟩
  rintro D ⟨x,a,b⟩
  exact ⟨x,a,b,fun _ _ h => (h.1 rfl).elim⟩

theorem refMem {W : Window G} {F : M.F} {f : Frame path R}
    (c : Chart G (axis W) (Update f) F) {p b : M.R} {k : M.N}
    (w : Written G (axis W) F p) (r : Ref f p k b) : (axis W).has b := by
  obtain ⟨s,L,U,A,i,rfl,_,v,_,rfl⟩ := r
  obtain ⟨t,u,z⟩ := w
  exact (sorted c t u _ _ _ _ z i v).1

/-- A physical lookup is intentionally partial outside the immutable history. -/
def Lookup (a b : M.R) := ∃ x k, a = Table.key (G:=G) x k ∧ Ref f (G.col x G.zero) k b

theorem lookupLow : Binary (M:=M) (Lookup f) := by
  intro _ _ _ _ a b
  refine exR ?_
  intro _ _ _ r _ x
  refine exN ?_
  intro _ _ _ u _ k
  have y := real (u.real x)
  have t := r.trans u
  exact ((real (t.real a)).eq (y.pair G ((num k).numeral G))).and
    (refLow f (G.col_def y (Local.Num.const _)) (num k) (real (t.real b)))

def lookup := (binary_family G (lookupLow f)).choose

theorem lookupAt (x : M.R) (k : M.N) (b : M.R) :
    G.edge (lookup f) (Table.key (G:=G) x k) b ↔ Ref f (G.col x G.zero) k b := by
  rw [lookup,(binary_family G (lookupLow f)).choose_spec]
  refine ⟨?_,fun r => ⟨x,k,rfl,r⟩⟩
  rintro ⟨y,i,e,r⟩
  obtain ⟨rfl,t⟩ := G.pair_eq e
  obtain rfl := G.numeral_inj t
  exact r

def Tag (x : M.R) (i : M.N) (b : M.R) :=
  (R5TRPropagate.entry R (col f x) i = R.zero ∧ b = absent G) ∨
    ∃ k H, R5TRPropagate.entry R (col f x) i = R.S (R.pair k H) ∧ Ref f (G.col x G.zero) k b

theorem entryLow {x : X → M.R} {i : X → M.N} (a : Real Γ x) (h : Local.Num Γ i) :
    Local.Num Γ (fun w => R5TRPropagate.entry R (col f (x w)) (i w)) := by
  unfold R5TRPropagate.entry
  rw [←f.p.pack]
  exact appLow (R:=R) (program_pr pr_rAt) ((appLow (R:=R) (program_pr pr_entries)
    (colLow f a)).pair G h)

theorem tagLow {x b : X → M.R} {i : X → M.N} (a : Real Γ x) (h : Local.Num Γ i)
    (z : Real Γ b) : Simple Γ (fun u => Tag f (x u) (i u) (b u)) := by
  have e := entryLow f a h
  refine ((e.eq (Local.Num.const _)).and (z.eq (Real.const _))).or (exN ?_)
  intro _ _ _ r _ k
  refine exN ?_
  intro _ _ _ u _ H
  have v := r.trans u
  have l := num (u.num k)
  rw [←f.p.succ,←f.p.pack]
  exact ((e.comp v).eq ((l.pair G (num H)).next G)).and
    (refLow f (G.col_def (a.comp v) (Local.Num.const _)) l (z.comp v))

def labels (s : M.R) := (binary_family G (E:=fun x b => Tag f x (pos f s x) b)
  (fun x b => tagLow f (real x) (posLow f (Real.const _) (real x)) (real b))).choose

theorem labelAt (s x b : M.R) : G.edge (labels f s) x b ↔ Tag f x (pos f s x) b :=
  (binary_family G (E:=fun x b => Tag f x (pos f s x) b)
    (fun x b => tagLow f (real x) (posLow f (Real.const _) (real x)) (real b))).choose_spec _ _

end
end R5TRBooks
