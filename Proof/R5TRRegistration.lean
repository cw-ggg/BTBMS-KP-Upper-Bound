import R5TRRegistrationOrigin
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

variable {N : Axis M} {F : M.F}

/- Project to exactly the rows of records written somewhere on the axis. -/
def actualRows (paid : Paid N) (F : M.F) (n : ℕ) : Rows G :=
  { rows f n with selected := written G paid F }

variable {f}

theorem actualAt (paid : Paid N) (c : Chart G N (Update f) F) (n : ℕ) (p : M.R) (l : M.N) (x : M.R) :
    (actualRows f paid F n).At p l x ↔ Written G N F p ∧ (rows f n).At p l x := by
  unfold Rows.At actualRows
  rw [written_iff]
  refine ⟨?_,fun h => ⟨h.1,h.2.2⟩⟩
  rintro ⟨a,v⟩
  obtain ⟨_,h,e⟩ := a
  exact ⟨⟨_,h,e⟩,(table_iff f _).mpr (chartRegistered c h e),v⟩

theorem actualFinite (facts : Facts M) (paid : Paid N) (c : Chart G N (Update f) F) (n : ℕ) :
    (actualRows f paid F n).FiniteRows := by
  have fin := finite f facts n
  have sub (p j x) (e : (actualRows f paid F n).At p j x) := ((actualAt paid c n p j x).mp e).2
  have inc (x) (e : (actualRows f paid F n).colors.has x) : (rows f n).colors.has x := by
    obtain ⟨p,j,a⟩ := e
    exact ⟨p,j,sub _ _ _ a⟩
  refine ⟨?_,fun p j x y a b => fin.unique _ _ _ _ (sub p j x a) (sub p j y b),
    ⟨fun x a => fin.linear.irrefl x (inc x a),
     fun x y z a b d => fin.linear.trans x y z (inc x a) (inc y b) (inc z d),
     fun x y a b => fin.linear.tri x y (inc x a) (inc y b)⟩⟩
  intro p
  obtain ⟨b,t⟩ := fin.bound p
  exact ⟨b,fun j x e => t _ _ (sub p j x e)⟩

theorem actualSources (paid : Paid N) (c : Chart G N (Update f) F) (n : ℕ) :
    f.Certified n (actualRows f paid F n) := by
  rintro _ ⟨p,l,x,h,rfl⟩
  exact sources f n _ ⟨p,l,x,((actualAt paid c n p l x).mp h).2,rfl⟩

theorem actualLocate (facts : Facts M) {paid : Paid N} (c : Chart G N (Update f) F)
    {g : M.N} {cmp : M.F} {q α t : M.R} (sig : ∃ token, α = G.pair q token)
    (h : ((fullTarget f paid F g cmp).row α).has t) : ∃ r, f.Hit (G.col q r) t := by
  obtain ⟨_,rfl⟩ := sig
  obtain ⟨r,s,a,j,b,l,d,e,x,_,_,_,u,v,_,_,_,_,_,_,_,_,w,z⟩ := fullOrigin facts c h
  exact ⟨r,s,a,j,b,l,d,e,x,u,v,w,z⟩

theorem actualEntrance {paid : Paid N} {g : M.N} {cmp : M.F} {α t : M.R}
    (h : ((fullTarget f paid F g cmp).row α).has t) : f.Survives g t :=
  entrance f ((target_iff f g cmp _ _).mpr ((fullTarget_iff f _ _ _ _ _ _).mp h).1)

/- This consequence is independent of the comparison of keys and of the
meaning of the order on pools. It uses every occurrence written on N. -/
theorem noReturn (facts : Facts M) {paid : Paid N} (c : Chart G N (Update f) F)
    {T : Rows G} {n : ℕ} (src : f.Certified n T) {q : M.R} (req : T.Request q)
    (token t : M.R) (cmp : M.F) :
    ¬ ((fullTarget f paid F (grade G n) cmp).row (G.pair q token)).has t := by
  intro h
  obtain ⟨r,p⟩ := actualLocate facts c ⟨token,rfl⟩ h
  obtain ⟨j,e,b⟩ := f.entrance (actualEntrance h)
  have u := req.1.1 r
  exact b (f.strict facts u (f.hitEdge src u p) e)

/- A nonempty fibre at the lower grade on the very same recursive chart.
The one-column presentation is not asserted to be a descending request. -/
theorem seedWritten {n : ℕ} {p : R5TRClock.Path ((n+1)+2) G} (a : Frame p R)
    (facts : Facts M) (sch : RealClock.Scheme G) (w : HasW G) (token : M.R) (cmp : M.F) :
    ∃ (N : Axis M) (paid : Paid N) (F : M.F) (q t : M.R),
      Chart G N (Update a) F ∧ (actualRows a paid F (n+1)).Offer (G.col q G.zero) ∧
      ((fullTarget a paid F (grade G n) cmp).row (G.pair q token)).has t := by
  obtain ⟨N,F,q,d,e,paid,c,z,b,u,r,s,_,v,h⟩ := twoUpdates a facts sch w token cmp
  refine ⟨N,paid,F,q,_,c,⟨_,_,_,(actualAt paid c _ _ _ _).mpr ⟨⟨_,z,u⟩,r⟩,s⟩,
    (fullTarget_iff a _ _ _ _ _ _).mpr ⟨(target_iff a _ _ _ _).mp h,?_⟩⟩
  rw [aliasMother,written_iff]
  exact ⟨_,b,v⟩

/- Reading below a raised, hole-free height uses precisely the original
relative address. The base log is not moved to a different source time. -/
theorem copyRead (facts : Facts M) {s a j k H b l v J r d X : M.N}
    (src : f.At s a j k H) (inside : InHeight R (R.pair a j) b)
    (dst : f.At s b l v J) (raised : H = raiseE R r d X) :
    let i := program pr_relative R (R.pair (R.pair a j) b)
    ∃ p B, cell R X i l p B ∧ v = shift R r d p ∧ J = raiseE R r d B := by
  let i := program pr_relative R (R.pair (R.pair a j) b)
  have raw : cell R H i l v J := by
    unfold cell i
    rw [←underCell facts src,relative facts inside]
    exact dst
  rw [raised] at raw
  have ne : program pr_slot R (R.pair (raiseE R r d X) (R.pair i l)) ≠ R.zero := by
    rw [show _ = R.S (R.pair v J) from raw, R.s, R.z]
    exact (R.M.zero _ |>.trans_lt (R.M.lt_next _)).ne'
  obtain ⟨p,B,w,e⟩ := copyOrigin facts r d X _ ne
  have eq := R.succ_injective (Eq.trans (Eq.symm raw) e)
  have x := congrArg R.left eq
  have y := congrArg R.right eq
  simp only [R.left_pair,R.right_pair] at x y
  exact ⟨p,B,w,x,y⟩

end
end R5TRRegistration
