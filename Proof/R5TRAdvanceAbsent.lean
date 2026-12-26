import R5TRAdvanceFind
import R5TRDictionary
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
namespace R5TRAdvance
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame R5TRReadback
open R5TRAssembly R5TRHigher R5TRHigher.Join R5TRBooks R5TRRegistration R5TRPropagate
open R5TRFibres R5TRPrice
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {s : Stage G} {u : Program.State a s} {J : Program a}
  {n : ℕ} {p d : Page G} {r t b x y v q tok : M.R}
open R5TRTrack R5TRCursor
open scoped R5WCode
local notation "K" => Table.key (G:=G)
local notation "pg" => u.r.p
local notation "atR" => u.r.p.cursor.atCut r
local notation "sizeOfCol" => fun w => R5TRTrack.program pr_count R (col f w)

theorem exhausted (tr : (R5TRCursor.program a).Trace n s u) (hr : (pg).axis.has r)
    (hit : ((pg).row a r (absent G)).has x) :
    (atR) x = R5TRTrack.program pr_count R (col f x) := by
  obtain ⟨c,v,_⟩ := fromTrace tr
  have dx := u.r.sound.source _ hit.1.1
  have e := (hit.2.resolve_right (by
    rintro ⟨_,_,_,ref⟩
    exact notAbsent a.W (refMem a.writes ((domainAt _ _ _ _).mp dx).2 ref) rfl)).1
  have hi := (R5TRDictionary.bounded v hr x).1
  rcases hi.eq_or_lt with eq|lt
  · rw [eq] at e ⊢
    rcases R5TRTerminal.at_cursor (R:=R) facts (col f x) (grade G n) with z|⟨i,H,z,_⟩
    · exact z
    exact (G.ar.succ_ne _ (show G.succ (R.pair i H) = G.zero by
      rw [Ground.succ,Ground.zero,f.p.succ,f.p.zero]; exact z.symm.trans e)).elim
  obtain ⟨i,H,z⟩ := slotBelow facts lt
  exact (G.ar.succ_ne _ (show G.succ (R.pair i H) = G.zero by
    rw [Ground.succ,Ground.zero,f.p.succ,f.p.zero]; exact z.symm.trans e)).elim

theorem bodies (tr : (R5TRCursor.program a).Trace n s u) (hr : (pg).axis.has r)
    (tx : ((pg).row a r (absent G)).has x) (ty : ((pg).row a r (absent G)).has y)
    (real : a.L = R5TRLastWord.L f a.W facts) :
    ((pg).row a r (absent G)).lt x y ↔
      G.edge a.L (K x ((sizeOfCol) x)) (K y ((sizeOfCol) y)) := by
  have dx := u.r.sound.source _ tx.1.1
  have dy := u.r.sound.source _ ty.1.1
  have hx := memHead a.W a.F f a.writes dx tx.2
  have hy := memHead a.W a.F f a.writes dy ty.2
  change G.edge (R5TRBooks.compare a.W f a.L) (K x ((atR) x)) (K y ((atR) y)) ↔ _
  dsimp only
  rw [←exhausted tr hr tx,←exhausted tr hr ty,real]
  exact R5TRLastWord.agreement facts a.writes dx dy hx hy

/-- Both columns end at their actual lengths. The strict price and the
comparison test concern the very same coordinate of the given bad stream. -/
theorem absentAt (tr : (R5TRCursor.program a).Trace n s u)
    (real : a.L = R5TRLastWord.L f a.W facts) (paid : a.P = price f a.W a.F a.w)
    (hr : (pg).axis.has r) (token : G.edge (tokens a.W a.F) q tok)
    {j : M.N} (fam : Support f (pg) r x j q) (old : Tag f x j (stamp G (G.pair q tok)))
    (hit : ((pg).row a r (R5TRBooks.absent G)).has x)
    (pick : Chosen G a.P ((pg).row a r (R5TRBooks.absent G)) v) :
    ∃ z i, let y := G.col v i
           let E := (pg).row a r (R5TRBooks.absent G)
           Used f x j q z ∧ G.edge (pg).marks r z ∧ Along a (pg) r (R5TRBooks.absent G) x z y (R5TRBooks.absent G) ∧
           cost f x < cost f y ∧ a.P.lt x y ∧
           (atR) x = (sizeOfCol) x ∧ (atR) y = (sizeOfCol) y ∧
           (E.lt x y ↔ G.edge a.L (K x ((sizeOfCol) x)) (K y ((sizeOfCol) y))) := by
  obtain ⟨z,_,use,sel,_⟩ := used u.r.sound hr token fam (u.r.sound.source _ hit.1.1) old
  have anc := use.choose_spec.2.2
  obtain ⟨i,path⟩ := first tr hr (absentFirst a _ _) anc sel pick
  have ty := pick.1.1 i
  refine ⟨z,i,use,sel,path,path.2.1.strict facts,?_,exhausted tr hr hit,exhausted tr hr ty,
    bodies tr hr hit ty real⟩
  rw [paid]
  exact path.2.1.priceLt facts a.W a.F a.w

end
end R5TRAdvance
