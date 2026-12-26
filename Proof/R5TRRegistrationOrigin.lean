import R5TRRegistrationSeed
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

/- Find the first chart entry sharing the prescribed address and stamp prefix.
The cutoff i+1 includes the request's immediate child. -/
def Shares (R : RawModel M.pred) (G : Ground M) (F : M.F) (s L D : M.N) (A tag : M.R) :=
  ∃ K E B, L ≤ K ∧ Prefix R G L E D B A ∧
    G.edge F tag (mother G s (R.M.atIndex E K) (data G K E B))

include f in
theorem sharesLow (F : M.F) (s L D : M.N) (A : M.R) : Unary (M:=M) (Shares R G F s L D A) := by
  intro _ _ _ t
  refine exN ?_
  intro _ _ _ p _ k
  refine exN ?_
  intro _ _ _ q _ e
  refine exR ?_
  intro _ _ _ r _ b
  have l := q.trans r
  have u := num (l.num k)
  have v := num (r.num e)
  have z := real b
  have d := (u.lt (Local.Num.const L)).neg
  rw [R.less] at d
  simp only [not_lt] at d
  exact d.and ((prefixLow f (Local.Num.const L) v (Local.Num.const D) z (Real.const A)).and
    ((real ((p.trans l).real t)).edge G (motherLow G (Local.Num.const s) (idxLow f v u)
       (dataLow G u v z)) (Term.const _)))

variable {f} {F : M.F} {N : Axis M} {s i L D : M.N} {A α tag : M.R}

theorem chartOrigin (paid : Paid N) (c : Chart G N (Update f) F) (u : N.has tag)
    (v : G.edge F tag (mother G s (R.M.atIndex D L) (data G L D A)))
    (lt : i < L) (eq : G.col A i = stamp G α) :
    ∃ E B C V β, Prefix R G i D E A B ∧ N.has β ∧ N.lt β (stamp G α) ∧
      G.edge F β (mother G s (R.M.atIndex D i) (data G i E B)) ∧
      N.has (stamp G α) ∧ G.edge F (stamp G α)
        (mother G s (R.M.atIndex D (R.M.S i)) (data G (R.M.S i) C V)) ∧
      Sent f s (R.M.atIndex D i) (R.M.atIndex D (R.M.S i)) (data G i E B) α := by
  obtain ⟨T,d⟩ := unary_family G.low (sharesLow f F s (R.M.S i) D A)
  have start : M.upper tag T := (d _).mpr ⟨L,D,A,(R.M.next _ _).mpr lt,
    ⟨fun _ _ => rfl,fun _ _ => rfl⟩,v⟩
  obtain ⟨γ,hγ,z,minimal⟩ := paid.wf T ⟨tag,u,start⟩
  obtain ⟨K,C,V,k,p,g⟩ := (d _).mp z
  obtain ⟨_,_,⟨_,j,E,B,_,_,rfl,he,pre,t,_,w⟩,old⟩ := (chartAt c hγ).mp g
  obtain ⟨rfl,_,de⟩ := motherInj he
  obtain ⟨rfl,rfl,rfl⟩ := dataInj de
  have l := (R.M.next _ _).mp k
  have ij := R.M.lt_next_iff.mp l
  have je : i = j := by
    rcases ij.eq_or_lt with e|e
    · exact e
    rcases old with ⟨⟨_,_,_,_,b⟩,_⟩|⟨β,y,hβ,b⟩
    · have a := (dataInj (motherInj b).2.2).1
      have zero : G.zero = (0 : M.N) := f.p.zero.trans R.z
      exact (not_lt.mpr (R.M.zero i) (a.trans zero ▸ e)).elim
    have m := (R.M.next _ _).mpr e
    exact (minimal β hβ b ((d β).mpr ⟨j,E,B,m,⟨fun n q => (p.1 n q).trans
      (pre.1 n (q.trans m)).symm,fun n q => (p.2 n q).trans
      (pre.2 n (q.trans_le m)).symm⟩,y⟩)).elim
  subst j
  have sig : γ = stamp G α := t.symm.trans ((p.2 i (R.M.lt_next i)).symm.trans eq)
  clear t
  subst γ
  have snt := sentOfStamp f w
  have last := R.M.lt_next i
  have pref : Prefix R G i D E A B := ⟨fun n q => (pre.1 _ q).trans
    (p.1 _ (q.trans last.le)).symm,fun n q => (pre.2 _ q).trans (p.2 _ (q.trans last)).symm⟩
  rcases old with ⟨_,_,a⟩|⟨β,y,hβ,b⟩
  · exact (G.ar.succ_ne _ (G.numeral_inj (G.pair_eq a).1)).elim
  refine ⟨E,B,C,V,β,pref,hβ,b,?_,hγ,?_,?_⟩
  · rw [←pref.1 _ le_rfl]; exact y
  · rw [p.1 _ le_rfl]; exact g
  rw [←pref.1 _ le_rfl,p.1 _ le_rfl]
  exact snt

/- The carrier here is the entire set of actual writes on the paid axis. -/
def Written (G : Ground M) (N : Axis M) (F : M.F) (p : M.R) := ∃ tag, N.has tag ∧ G.edge F tag p

omit [LinearOrder M.N] [Zero M.N] in
theorem writtenLow (G : Ground M) (paid : Paid N) (F : M.F) : Unary (M:=M) (Written G N F) := by
  intro _ _ _ t
  exact exR fun _ r _ b => (paid.low.has b).and (G.edge_def (Term.const _) b (r.real t))

def written (G : Ground M) (paid : Paid N) (F : M.F) := (unary_family G.low (writtenLow G paid F)).choose

omit [LinearOrder M.N] [Zero M.N] in
theorem written_iff (G : Ground M) (paid : Paid N) (F : M.F) (p : M.R) :
    M.upper p (written G paid F) ↔ Written G N F p :=
  (unary_family G.low (writtenLow G paid F)).choose_spec _

omit [LinearOrder M.N] [Zero M.N] in
theorem aliasMother (G : Ground M) (s a j : M.N) (d : M.R) :
    G.col (name G s a j d) G.zero = mother G s a d :=
  M.real_ext fun _ => (G.col_mem _ _ _).trans (G.left _ _ _)

variable (f)

def Here (paid : Paid N) (F : M.F) (g : M.N) (α t : M.R) :=
  Fibre f g α t ∧ M.upper (G.col t G.zero) (written G paid F)

theorem hereLow (paid : Paid N) (F : M.F) (g : M.N) : Binary (M:=M) (Here f paid F g) :=
  fun u v => (fibreLow f g u v).and
    ((G.col_def (real v) (Local.Num.const _)).elem (Term.const _))

def fullTarget (paid : Paid N) (F : M.F) (g : M.N) (cmp : M.F) : Pools G :=
  ⟨(binary_family G (hereLow f paid F g)).choose,cmp⟩

theorem fullTarget_iff (paid : Paid N) (F : M.F) (g : M.N) (cmp : M.F) (α t : M.R) :
    ((fullTarget f paid F g cmp).row α).has t ↔ Here f paid F g α t :=
  (binary_family G (hereLow f paid F g)).choose_spec _ _

variable {f}

theorem fullAt (paid : Paid N) (c : Chart G N (Update f) F) (g : M.N) (cmp : M.F) (α t : M.R) :
    ((fullTarget f paid F g cmp).row α).has t ↔ ∃ s L D A l,
      Written G N F (mother G s (R.M.atIndex D L) (data G L D A)) ∧
      First f g s (R.M.atIndex D L) l ∧ Label f s L D A l α ∧
      t = name G s (R.M.atIndex D L) l (data G L D A) := by
  rw [fullTarget_iff]
  constructor
  · rintro ⟨⟨s,L,D,A,l,_,u,v,rfl⟩,h⟩
    rw [aliasMother,written_iff] at h
    exact ⟨_,_,_,_,_,h,u,v,rfl⟩
  rintro ⟨s,L,D,A,l,⟨β,h,e⟩,u,v,rfl⟩
  exact ⟨⟨s,L,D,A,l,(table_iff f _).mpr (chartRegistered c h e),u,v,rfl⟩,
    by rw [aliasMother,written_iff]; exact ⟨β,h,e⟩⟩

theorem fullOrigin (facts : Facts M) {paid : Paid N} (c : Chart G N (Update f) F)
    {g : M.N} {cmp : M.F} {q token t : M.R}
    (h : ((fullTarget f paid F g cmp).row (G.pair q token)).has t) :
    ∃ r s a j b l d e x β y u, G.col q r = G.pair x (name G s a j d) ∧
      t = name G s b l e ∧ N.has β ∧ N.lt β (stamp G (G.pair q token)) ∧
      G.edge F β (mother G s a d) ∧ N.has (stamp G (G.pair q token)) ∧
      G.edge F (stamp G (G.pair q token)) (mother G s y u) ∧
      Step f s a y ∧ InHeight R (R.pair a j) y ∧ First f g s b l ∧
      InHeight R (R.pair a j) b ∧ f.Points s b l a := by
  obtain ⟨s,L,D,A,l,⟨tag,hγ,v⟩,e,⟨i,H,lt,eq,z⟩,rfl⟩ := (fullAt paid c _ _ _ _).mp h
  obtain ⟨E,B,C,V,β,_,hβ,b,p,d,w,_,_,r,j,x,_,_,sig,o,_,inside⟩ :=
    chartOrigin paid c hγ v lt eq
  obtain ⟨rfl,rfl⟩ := G.pair_eq sig
  have log := unpack f ((table_iff f _).mpr (chartRegistered c hγ v))
  have hit := f.recordPoints facts (log.record facts) (i:=i) (j:=j) (l:=l) lt inside z
  exact ⟨r,s,_,j,_,l,_,_,x,β,_,_,o,rfl,hβ,b,p,d,w,(log.2 i lt).1,inside,e,hit⟩

end
end R5TRRegistration
