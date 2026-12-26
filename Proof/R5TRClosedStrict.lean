import R5TRClosedStrictLog
import R5TRJoinedActual
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace R5TRClosedStrict
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRAssembly R5TRNeighbors R5TRJoined
open R5TRClosed (compareAt)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {x y : M.R}

/-- The log starts at the very root of y. Only its endpoints need be closed. -/
theorem pairStrict (facts : Facts M) (pair : ClosedPair f x y) :
    (R5TRClosed.pool f).lt (root G x) (root G y) := by
  obtain ⟨s,a,b,E,B,D,A,ex,lx,tx,ey,_,ty,L,j,H,k,i,log,src,lt,eq⟩ := pair
  have cl : Closed f s b := tx ▸ lx.1
  rw [rootAt ex,rootAt ey,←ty]
  apply (compareAt f cl log.1).mpr
  obtain ⟨_,_,_,entry,res,_⟩ := R5TRSplit.rootAt facts src lt
  subst eq
  obtain ⟨_,ca,za⟩ := log.1
  obtain ⟨_,cb,zb⟩ := cl
  exact (rule facts (f.p.valid s) _ _ _ _ _ (history facts log) entry res).2
    ((R5TRNest.readAns facts ca).1 za) ((R5TRNest.readAns facts cb).1 zb)

/-- Exactly the strict field on the unspecialized domain. -/
theorem strict (facts : Facts M) (q : M.R) :
    ∀ u x y, Located f q u x → ClosedPair f x y →
      (R5TRClosed.pool f).lt (root G x) (root G y) :=
  fun _ _ _ _ pair => pairStrict facts pair

/-- On this domain the remaining closed bound is precisely physical selection. -/
theorem bound_iff (a : Start f facts) (pair : ClosedPair f x y) :
    (closed f).has x ∧ Below G (rate f a.W) (closed f) x y ↔
      ∃ i, root G y = root G (G.col (chosen a).choose i) := by
  rw [below_iff a pair, and_iff_right (member pair), and_iff_left (pairStrict facts pair)]

/-- The new strict field can be filled without using selection. -/
theorem selectedBlocks_iff (a : Start f facts) (q tok : M.R) :
    SelectedBlocks a q tok ↔
      (∀ u x y, Located f q u x → ClosedPair f x y →
        ∃ i, root G y = root G (G.col (chosen a).choose i)) ∧
      OldStrict a q ∧ Reads a (closed f) q tok :=
  ⟨fun h => ⟨h.selected,h.old,h.read⟩, fun h => ⟨h.1,strict facts q,h.2.1,h.2.2⟩⟩
end
end R5TRClosedStrict
