import R5TRExtraLogOrigin
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRExtraLog
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5WCode Encodable Denumerable
open OmegaY.PTO.Gap.SetTree (Term pair_inj)
open R5TRRegistration (Prefix data free stamp Closed Step Sent step_iff motherInj dataInj
  idxLow closedLow stepLow prefixLow dataLow motherLow sentLow Root rootLow)
open R5TRLater.Proposal (Extra)
open R5TRAssembly.Request (allSlots)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R)

open R5TRRegistration (First Label Written written written_iff firstLow labelLow)
variable {N : Axis M} {F : M.F}

/-- Exactly the written occurrences of the first unpaid slot on the named fibre. -/
def Here (paid : Paid N) (F : M.F) (g : M.N) (α t : M.R) := ∃ s L D A l,
  M.upper (mother G s (R.M.atIndex D L) (data G L D A)) (written G paid F) ∧
  First f g s (R.M.atIndex D L) l ∧ Label f s L D A l α ∧
  t = name G s (R.M.atIndex D L) l (data G L D A)

theorem hereLow (paid : Paid N) (F : M.F) (g : M.N) : Binary (M:=M) (Here f paid F g) := by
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

def fullTarget (paid : Paid N) (F : M.F) (g : M.N) (cmp : M.F) : Pools G :=
  ⟨(binary_family G (hereLow f paid F g)).choose,cmp⟩

theorem fullTarget_iff (paid : Paid N) (F : M.F) (g : M.N) (cmp : M.F) (α t : M.R) :
    ((fullTarget f paid F g cmp).row α).has t ↔ Here f paid F g α t :=
  (binary_family G (hereLow f paid F g)).choose_spec _ _

variable {f}

theorem fullAt (paid : Paid N) (F : M.F) (g : M.N) (cmp : M.F) (α t : M.R) :
    ((fullTarget f paid F g cmp).row α).has t ↔ ∃ s L D A l,
      Written G N F (mother G s (R.M.atIndex D L) (data G L D A)) ∧
      First f g s (R.M.atIndex D L) l ∧ Label f s L D A l α ∧
      t = name G s (R.M.atIndex D L) l (data G L D A) := by
  rw [fullTarget_iff]
  simp only [Here,written_iff]

theorem fullOrigin (facts : Facts M) {paid : Paid N} (c : Chart G N (Update f) F)
    {g : M.N} {cmp : M.F} {q token t : M.R}
    {T : Rows G} (pres : R5TRReadback.Presentation T q)
    (h : ((fullTarget f paid F g cmp).row (G.pair q token)).has t) :
    ∃ r s a j b l d e x β y u, G.col q r = G.pair x (name G s a j d) ∧
      t = name G s b l e ∧ N.has β ∧ N.lt β (stamp G (G.pair q token)) ∧
      G.edge F β (mother G s a d) ∧ N.has (stamp G (G.pair q token)) ∧
      G.edge F (stamp G (G.pair q token)) (mother G s y u) ∧
      Step f s a y ∧ InHeight R (R.pair a j) y ∧ First f g s b l ∧
      InHeight R (R.pair a j) b ∧ f.Points s b l a := by
  obtain ⟨s,L,D,A,l,⟨tag,hγ,v⟩,e,⟨i,H,lt,eq,z⟩,rfl⟩ := (fullAt paid F _ _ _ _).mp h
  obtain ⟨E,B,C,V,β,_,hβ,b,p,d,w,dispatch⟩ := chartOrigin paid c hγ v lt eq
  obtain ⟨_,_,r,j,x,_,_,sig,o,_,inside⟩ := (ordinary f pres).mp dispatch
  obtain ⟨rfl,rfl⟩ := G.pair_eq sig
  have log := unpack f ((table_iff f _).mpr (chartRegistered c hγ v))
  have hit := f.recordPoints facts (log.record facts) (i:=i) (j:=j) (l:=l) lt inside z
  exact ⟨r,s,_,j,_,l,_,_,x,β,_,_,o,rfl,hβ,b,p,d,w,(log.2 i lt).1,inside,e,hit⟩

theorem actualLocate (facts : Facts M) {paid : Paid N} (c : Chart G N (Update f) F)
    {g : M.N} {cmp : M.F} {q tok t : M.R} {T : Rows G} (pres : R5TRReadback.Presentation T q)
    (h : ((fullTarget f paid F g cmp).row (G.pair q tok)).has t) : ∃ r, f.Hit (G.col q r) t := by
  obtain ⟨r,s,a,j,b,l,d,e,x,_,_,_,u,v,_,_,_,_,_,_,_,_,w,z⟩ := fullOrigin facts c pres h
  exact ⟨r,s,a,j,b,l,d,e,x,u,v,w,z⟩

theorem actualEntrance {paid : Paid N} {g : M.N} {cmp : M.F} {α t : M.R}
    (h : ((fullTarget f paid F g cmp).row α).has t) : f.Survives g t := by
  obtain ⟨s,_,_,_,j,_,⟨⟨k,H,a,u⟩,_⟩,_,rfl⟩ := (fullTarget_iff f _ _ _ _ _ _).mp h
  exact ⟨s,_,j,_,k,H,rfl,a,u⟩

end
end R5TRExtraLog
