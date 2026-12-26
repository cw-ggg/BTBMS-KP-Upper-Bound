import R5TRPriceMinimum
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRPrice
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks
open scoped R5WCode
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {X : Type} {Γ : Ctx M X}
  {W : Window G} {F H C : M.F} {P : Axis M} {x y z q tok t : M.R}
variable {v b u : M.R} {L : M.F} {w : HasW G}
variable {k i : M.N} (facts : Facts M)
open R5TRNest (Logged atPrefix seesEarlier idNum)
variable {j s a : M.N} {g : M.R}

include facts in
theorem Ancestor.refs (anc : Ancestor f x y) (c : Chart G (axis W) (Update f) F)
    (dy : M.upper y (domain W F f)) (ey : G.col y G.zero = mother G s a g)
    (p : k < R.S (program pr_number R a)) :
    Ref f (G.col x G.zero) k b ↔ Ref f (G.col y G.zero) k b := by
  obtain ⟨t,n,D,A,r,E,B,ex,l,lt,pre,eq⟩ := anc
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (eq.symm.trans ey)
  have ly := atPrefix c dy pre eq
  constructor
  · rintro ⟨_,_,_,_,i,m,_,h,rfl,v⟩
    obtain ⟨rfl,_,b'⟩ := motherInj (ex.symm.trans m)
    obtain ⟨rfl,rfl,rfl⟩ := dataInj b'
    have hi : i < r := by
      rw [R.s] at p
      rcases lt_trichotomy i r with u|rfl|u
      · exact u
      · exact (lt_irrefl _ p).elim
      have rev := (l.record facts).increasing facts _ _ u h.le
      exact ((R.M.next _ _).mpr rev).not_gt ((R.M.lt_next _).trans p) |>.elim
    exact ⟨_,_,_,_,i,ly.2.1,ly.1,hi,by rw [pre.1 _ hi.le],(pre.2 _ hi).trans v⟩
  rintro ⟨_,_,_,_,i,m,_,h,rfl,v⟩
  obtain ⟨rfl,_,b'⟩ := motherInj (eq.symm.trans m)
  obtain ⟨rfl,rfl,rfl⟩ := dataInj b'
  exact ⟨_,_,_,_,i,ex,l,h.trans lt,by rw [pre.1 _ h.le],(pre.2 _ h).symm.trans v⟩

/-- Equality also holds on unused one-based query positions. -/
theorem Ancestor.lookup (anc : Ancestor f x y) (c : Chart G (axis W) (Update f) F)
    (dy : M.upper y (domain W F f)) (ey : G.col y G.zero = mother G s a g)
    (p : k < R.S (program pr_number R a)) :
    G.col ((frozen W f facts).data (G.col x G.zero)) k =
      G.col ((frozen W f facts).data (G.col y G.zero)) k := by
  have use (z) : R5TRFibres.Query W f z k (G.col ((frozen W f facts).data z) k) :=
    ((binary_family G (allLow W f)).choose_spec z _).mp ((frozen W f facts).single z).choose_spec.1 k
  have e (b) := anc.refs (b:=b) facts c dy ey p
  apply (querySingle W f facts _ k).unique (use (G.col x G.zero))
  unfold R5TRFibres.Query
  simp only [e]
  exact use _

include facts in
/-- Both cursors may be on a later clock. A common nonempty label on
these two aliases identifies one physical parent inside the shared log. -/
theorem Ancestor.commonExit (anc : Ancestor f x y) (c : Chart G (axis W) (Update f) F)
    (dx : M.upper x (domain W F f)) (dy : M.upper y (domain W F f))
    (tx : Tag f x i b) (ty : Tag f y j b) (present : b ≠ absent G) :
    ∃ t r d a g p J K,
      G.col x G.zero = mother G t r d ∧ G.col y G.zero = mother G t a g ∧
      f.At t r i (R.S (program pr_number R p)) J ∧ f.At t a j (R.S (program pr_number R p)) K ∧
      R5TRNest.sees R r p ∧ R5TRNest.sees R a p ∧
      cost f x < cost f y ∧ cost f y < size R (f.p.stateAt t) p := by
  have strict := anc.strict facts
  obtain ⟨t,n,D,A,r,E,B,ex,l,lt,pre,eq⟩ := anc
  have ly := atPrefix c dy pre eq
  have lx := atPrefix c dx (i:=n) (D:=D) (A:=A) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ ex
  obtain ⟨u,J,hu,bx,xs⟩ := lx.tag tx present
  obtain ⟨v,K,hv,by',ys⟩ := ly.tag ty present
  have same := (pre.2 _ hv).symm.trans by'
  have hb := (memHead W F f c dx tx).2
  have no := (namesPaid W).order.irrefl _ hb
  have ev : v = u := by
    rcases lt_trichotomy v u with o|o|o
    · exact (no (by simpa only [bx,same] using (lx.below c dx hu (hv.trans lt)).mpr o)).elim
    · exact o
    exact (no (by simpa only [bx,same] using (lx.below c dx (hv.trans lt) hu).mpr o)).elim
  subst v
  have sy := ly.2.2
  rw [pre.1 _ le_rfl] at sy
  unfold idNum at ys
  rw [pre.1 _ hv.le] at ys
  refine ⟨_,_,_,_,_,_,_,_,ex,eq,(slot_of_column R facts lx.2.2 _).trans xs,
    (slot_of_column R facts sy _).trans ys,seesEarlier facts l hu le_rfl,
    seesEarlier facts l hv lt.le,strict,?_⟩
  rw [costAt f eq]
  exact history f facts l hv lt.le

end
end R5TRPrice
