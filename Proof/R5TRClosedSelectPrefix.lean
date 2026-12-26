import R5TRClosedSelectBody
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosedSelect
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRFibres R5TRNeighbors R5TRAssembly
open R5TRJoined (root rootAt rate closed chosen below_iff Bounds)
open R5TRClosed (record)
open R5TRPropagate (event Register)
open R5TRBooks (domainAt)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {q x y u p b : M.R} {s L D t : M.N} {A : M.R}
local notation "free₀" => free G (G.numeral G.zero)
local notation "start₀" => event G G.zero false
local notation "row₀" => R5TRJoined.row a free₀

/-- Actual writes have a nonempty log, and its first signature is free. -/
theorem freeLink (write : Written G (axis a.W) a.F
    (mother G s (R.M.atIndex D L) (data G L D A))) :
    0 < L ∧ G.col A 0 = free₀ := by
  obtain ⟨tag,h,w⟩ := write
  obtain ⟨_,_,⟨_,n,_,_,_,_,_,e,_⟩,_⟩ := (chartAt a.writes h).mp w
  have pos : 0 < L := by
    rw [(dataInj (motherInj e).2.2).1]
    exact (R.M.zero _).trans_lt (R.M.lt_next _)
  refine ⟨pos,?_⟩
  rcases (R5TRBooks.sorted a.writes tag h _ _ _ _ w 0 pos).1 with ⟨z,hz,u⟩|⟨z,_,u⟩
  · change z = G.numeral G.zero at hz
    rw [←u,hz]; rfl
  obtain ⟨_,_,_,_,_,_,hb,_,prev,_⟩ := chartOrigin (axisPaid a.W) a.writes h w pos (α:=z) u.symm
  obtain ⟨_,_,⟨_,j,_,_,_,_,_,g,_⟩,_⟩ := (chartAt a.writes hb).mp prev
  exact ((R.M.zero j).trans_lt (R.M.lt_next j)).ne ((dataInj (motherInj g).2.2).1) |>.elim

theorem rowEq (a : Start f facts) : R5TRClosed.firstPool a = R5TRJoined.row a free₀ := by
  rw [R5TRClosed.firstPool,Page.nakedRow]

theorem rowChosen (f : Frame path R) (facts : Facts M) (w : HasW G) (sch : RealClock.Scheme G) :
    let a := Start.actual f facts w sch
    ∃! v, Chosen G a.P (R5TRJoined.row a free₀) v := by
  intro a
  have h : Bad G (R5TRJoined.row a free₀) := by
    rw [←rowEq]
    exact R5TRClosedKeys.badFirst f facts w sch
  exact chooseBad G _ _ a.price.paid (poolDefined a.w _ _ _) (fun _ r => a.price.support _ r.1.1) h

/-- Recover an actual coordinate of the original free row. Its membership
in the restricted row is equivalent to the requested physical hit. -/
theorem original (family : a.FamilyAt q) {v : M.R} (ch : Chosen G a.P (row₀) v)
    (loc : Located f q u x) (pair : ClosedPair f x y) :
    ∃ j s b d c, G.col (G.col v j) G.zero = mother G s c d ∧ Step f s b c ∧
      root G y = record G s b ∧
      ((initial a).has (G.col v j) ↔ ∃ i, root G y = root G (G.col (chosen a).choose i)) := by
  obtain ⟨z,matchRoot⟩ := align facts loc pair
  obtain ⟨p,mom,sel⟩ := a.back family (R5TRPropagate.here G G.zero false) z
  obtain ⟨tag,ht,w⟩ := a.written _ (family z)
  obtain ⟨s,L,D,A,g,e⟩ := chartRegistered a.writes ht w
  have eq := matchRoot s L D A g e
  rw [e] at w
  have ⟨pos,first⟩ := freeLink (a:=a) ⟨tag,ht,w⟩
  rw [Register.mom,e] at mom
  have bad : Bad G (R5TRJoined.row a (G.col A 0)) := by rw [first]; exact ⟨v,ch.1⟩
  obtain ⟨E,B,r,pre,er,hr,pick⟩ := R5TROldColumn.selectedPrefix facts a.writes a.chart sel mom pos bad
  rw [first] at hr pick
  obtain ⟨_,v',ch',j,rfl⟩ := (R5TRBooks.read a.chart (R5TRPropagate.here G _ _) hr r).mp pick
  have uniq := chooseBad G _ _ a.price.paid (poolDefined a.w a.H a.cmp free₀)
    (fun _ r => a.price.support _ r.1.1) ⟨v,ch.1⟩
  obtain rfl := uniq.unique ch' ch
  refine ⟨j,s,_,_,_,er,(g.2 0 pos).1,eq,?_⟩
  rw [eq]
  constructor
  · rintro ⟨_,_,_,_,_,_,em,i,hit⟩
    obtain ⟨rfl,_,d⟩ := motherInj (er.symm.trans em)
    obtain ⟨rfl,rfl,rfl⟩ := dataInj d
    rw [pre.1 0 (R.M.zero _)] at hit
    exact ⟨i,hit⟩
  rintro ⟨i,hit⟩
  refine ⟨by rw [rowEq]; exact ch.1.1 j,_,_,_,_,g.prefix ((R.M.next _ _).mpr pos) pre,?_,i,?_⟩
  · rw [pre.1 _ le_rfl]; exact er
  rw [pre.1 0 (R.M.zero _)]
  exact hit
end
end R5TRClosedSelect
