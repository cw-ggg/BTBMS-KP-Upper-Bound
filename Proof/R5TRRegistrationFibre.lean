import R5TRRegistrationLow
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRRegistration
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5WCode Encodable Denumerable
open OmegaY.PTO.Gap.SetTree (Term pair_inj)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R)

/- Stop at the first position whose attached height is unpaid. -/
def Ready (g s b l : M.N) := ∃ k H, f.At s b l k H ∧ ¬ M.pred lessIndex ((readings path).level H) g

def First (g s b l : M.N) := Ready f g s b l ∧ ∀ j, M.pred lessIndex j l → ¬ Ready f g s b j

variable {X : Type} {Γ : Ctx M X} {s b l : X → M.N}

theorem readyLow (g : M.N) (t : Local.Num Γ s) (v : Local.Num Γ b) (u : Local.Num Γ l) :
    Simple Γ (fun w => Ready f g (s w) (b w) (l w)) := by
  refine exN ?_
  intro _ _ _ p _ k
  refine exN ?_
  intro _ _ _ q _ h
  have z := p.trans q
  exact (f.atLow (t.comp z) (v.comp z) (u.comp z) (num (q.num k)) (num h)).and
    (((levelLow (path:=path) R (num h)).lt (Local.Num.const _)).neg)

theorem firstLow (g : M.N) (t : Local.Num Γ s) (v : Local.Num Γ b) (u : Local.Num Γ l) :
    Simple Γ (fun w => First f g (s w) (b w) (l w)) := by
  refine (readyLow f g t v u).and (allN ?_)
  intro _ _ _ p _ h
  exact ((num h).lt (u.comp p)).imp (readyLow f g (t.comp p) (v.comp p) (num h)).neg

theorem firstExists {g t a : M.N} (h : ∃ j, Ready f g t a j) : ∃! j, First f g t a j := by
  obtain ⟨j,e⟩ := leastNumber G (P:=Ready f g t a)
    (readyLow f g (Local.Num.const _) (Local.Num.const _) (num (numId M))) h
  refine ⟨j,e,fun i a' => ?_⟩
  exact G.ar.linear.trichotomous _ _ (fun l' => e.2 _ l' a'.1) (fun l' => a'.2 _ l' e.1)

/- Only the physical parent number and the stamp at that entry are used
for fibre membership. In particular, no range or request index is tested. -/
def Label (s L D : M.N) (A : M.R) (l : M.N) (α : M.R) := ∃ i H, i < L ∧
  G.col A i = stamp G α ∧ f.At s (R.M.atIndex D L) l (R.S (program pr_number R (R.M.atIndex D i))) H

def Fibre (g : M.N) (α t : M.R) := ∃ s L D A l,
  M.upper (mother G s (R.M.atIndex D L) (data G L D A)) (table f) ∧
  First f g s (R.M.atIndex D L) l ∧ Label f s L D A l α ∧
  t = name G s (R.M.atIndex D L) l (data G L D A)

theorem labelLow {L D : X → M.N} {A α : X → M.R}
    (t : Local.Num Γ s) (u : Local.Num Γ L) (v : Local.Num Γ D)
    (a : Real Γ A) (z : Local.Num Γ l) (r : Real Γ α) :
    Simple Γ (fun w => Label f (s w) (L w) (D w) (A w) (l w) (α w)) := by
  unfold Label
  simp only [←R.less,←f.p.succ]
  refine exN ?_
  intro _ _ _ p _ i
  refine exN ?_
  intro _ _ _ q _ h
  have k := p.trans q
  have j := num (q.num i)
  have d := v.comp k
  have n := appLow (R:=R) (program_pr pr_number) (idxLow f d j)
  exact (j.lt (u.comp k)).and (((G.col_def (a.comp k) j).eq
    ((Real.const _).pair G (r.comp k))).and (f.atLow (t.comp k) (idxLow f d (u.comp k))
    (z.comp k) (n.next G) (num h)))

theorem fibreLow (g : M.N) : Binary (M:=M) (Fibre f g) := by
  intro _ _ _ _ x y
  refine exN ?_
  intro _ _ _ p _ t
  refine exN ?_
  intro _ _ _ q _ h
  refine exN ?_
  intro _ _ _ r _ v
  refine exR ?_
  intro _ _ _ k _ a
  refine exN ?_
  intro _ _ _ z _ j
  have u := k.trans z
  have n := r.trans u
  have e := q.trans n
  have c := p.trans e
  have s' := num (e.num t)
  have l' := num (n.num h)
  have d' := num (u.num v)
  have a' := real (z.real a)
  have b' := idxLow f d' l'
  have j' := num j
  have o := dataLow G l' d' a'
  exact ((motherLow G s' b' o).elem (Term.const _)).and ((firstLow f g s' b' j').and
    ((labelLow f s' l' d' a' j' (real (c.real x))).and
    ((real (c.real y)).eq (nameLow s' b' j' o))))

def target (g : M.N) (cmp : M.F) : Pools G := ⟨(binary_family G (fibreLow f g)).choose,cmp⟩

theorem target_iff (g : M.N) (cmp : M.F) (α t : M.R) :
    ((target f g cmp).row α).has t ↔ Fibre f g α t := (binary_family G (fibreLow f g)).choose_spec _ _

theorem unpack {s L D : M.N} {A : M.R}
    (h : M.upper (mother G s (R.M.atIndex D L) (data G L D A)) (table f)) : Log f s L D A := by
  obtain ⟨_,_,_,_,w,z⟩ := (table_iff f _).mp h
  obtain ⟨rfl,_,e⟩ := motherInj z
  obtain ⟨rfl,rfl,rfl⟩ := dataInj e
  exact w

theorem entrance {g : M.N} {cmp : M.F} {α t : M.R} (h : ((target f g cmp).row α).has t) :
    f.Survives g t := by
  obtain ⟨s,L,D,A,j,_,⟨⟨k,H,a,u⟩,_⟩,_,rfl⟩ := (target_iff f _ _ _ _).mp h
  exact ⟨s,_,j,_,k,H,rfl,a,u⟩

theorem original (facts : Facts M) {g : M.N} {cmp : M.F} {q token t : M.R}
    (h : ((target f g cmp).row (G.pair q token)).has t) :
    ∃ r s a j b l d e x, G.col q r = G.pair x (name G s a j d) ∧ t = name G s b l e ∧
      M.upper (mother G s a d) (table f) ∧ First f g s b l ∧
      InHeight R (R.pair a j) b ∧ f.Points s b l a := by
  obtain ⟨s,L,D,A,l,u,y,⟨i,H,v,w,z⟩,rfl⟩ := (target_iff f _ _ _ _).mp h
  have h' := unpack f u
  obtain ⟨_,E,B,p,k⟩ := h'.2 i v
  rw [w] at k
  obtain ⟨_,_,r,j,x,_,_,eq,o,_,inside⟩ := sentOfStamp f k
  obtain ⟨rfl,rfl⟩ := G.pair_eq eq
  have hit := f.recordPoints facts (h'.record facts) (i:=i) (j:=j) (l:=l) v inside z
  refine ⟨r,s,_,j,_,l,_,_,x,o,rfl,(table_iff f _).mpr ?_,y,hit⟩
  exact ⟨s,i,E,B,h'.prefix v.le p,by rw [p.1 _ le_rfl]⟩

theorem locate (facts : Facts M) {g : M.N} {cmp : M.F} {q α t : M.R}
    (sig : ∃ token, α = G.pair q token) (h : ((target f g cmp).row α).has t) :
    ∃ r, f.Hit (G.col q r) t := by
  obtain ⟨_,rfl⟩ := sig
  obtain ⟨r,s,a,j,b,l,d,e,x,u,v,_,_,w,z⟩ := original f facts h
  exact ⟨r,s,a,j,b,l,d,e,x,u,v,w,z⟩

/- In a stored history the parent lookup cannot match two positions. -/
theorem labelUnique (facts : Facts M) {s L D l : M.N} {A α β : M.R}
    (z : Log f s L D A) (u : Label f s L D A l α) (v : Label f s L D A l β) : α = β := by
  obtain ⟨i,_,p,a,k⟩ := u
  obtain ⟨j,_,q,b,h⟩ := v
  have e := congrArg R.left (R.succ_injective (Eq.trans (Eq.symm k) h))
  rw [R.left_pair,R.left_pair] at e
  have n := R.succ_injective e
  have ij : i = j := by
    rcases lt_trichotomy i j with t|t|t
    · exact ((z.record facts).increasing facts _ _ t q.le).ne n |>.elim
    · exact t
    exact ((z.record facts).increasing facts _ _ t p.le).ne n.symm |>.elim
  subst j
  exact (G.pair_eq (a.symm.trans b)).2

theorem aliasUnique {g : M.N} {cmp : M.F} {α β d : M.R} {s b j k : M.N}
    (u : ((target f g cmp).row α).has (name G s b j d))
    (v : ((target f g cmp).row β).has (name G s b k d)) : j = k := by
  obtain ⟨_,_,_,_,_,_,x,_,e⟩ := (target_iff f _ _ _ _).mp u
  obtain ⟨_,_,_,_,_,_,y,_,r⟩ := (target_iff f _ _ _ _).mp v
  obtain ⟨rfl,eq,rfl,_⟩ := nameInj e
  obtain ⟨rfl,eq',rfl,_⟩ := nameInj r
  rw [←eq] at x
  rw [←eq'] at y
  exact G.ar.linear.trichotomous _ _ (fun t => y.2 _ t x.1) (fun t => x.2 _ t y.1)

end
end R5TRRegistration
