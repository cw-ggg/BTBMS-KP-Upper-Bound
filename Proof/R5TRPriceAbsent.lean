import R5TRPriceInitial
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
open OneY.PairPTO OneY.PairPTO.Calibration Encodable Denumerable
open GapStudy.ThreeSort.Arithmetic OmegaY.PTO.Sentence

/-- At a genuine cut the missing label means the cursor is precisely at
the end of the original row. No dummy exit edge is added. -/
theorem exhausted (facts : Facts M) (c : Chart G (axis W) (Update f) F)
    (d : M.upper x (domain W F f)) {k : M.N} {r : Bool}
    (tag : Tag f x (R5TRBooks.pos f (event G k r) x) (absent G)) :
    let j := R5TRBooks.pos f (event G k r) x
    j = program pr_count R (col f x) ∧ R5TRPropagate.entry R (col f x) j = R.zero ∧
    ¬ bare f (x,j) := by
  have e := (tag.resolve_right (by
    rintro ⟨_,_,_,ref⟩
    exact notAbsent W (refMem c ((domainAt W F f x).mp d).2 ref) rfl)).1
  refine ⟨?_,e,?_⟩
  · have law := transfer facts R (P:=fun B z =>
        R5TRPropagate.entry B (B.left z) (B.right z) = B.zero →
          ¬ B.right z < program pr_count B (B.left z))
      (by unfold R5TRPropagate.entry; track_pr) (by
        intro z
        unfold R5TRPropagate.entry
        action_std
        intro a lt
        rw [List.getElem?_eq_getElem lt] at a
        cases a)
      (R.pair (col f x) (R5TRBooks.pos f (event G k r) x))
    simp only [R.left_pair,R.right_pair] at law
    refine le_antisymm ?_ (le_of_not_gt (law e))
    rw [finitePos]
    exact (min_le_right _ _).trans (le_of_lt_or_eq (motion R facts R.zero R.zero (col f x) R.zero).2.2.2.2)
  rintro ⟨p,t⟩
  exact G.ar.succ_ne _ (show G.succ (R.pair p R.zero) = G.zero by
    unfold Ground.succ Ground.zero
    rw [f.p.succ,f.p.zero]; exact t.symm.trans e)

local notation "P₀" => price f W F w
local notation "C₀" => R5TRBooks.compare W f L
local notation "cursor" => R5TRBooks.pos f

/-- At an absent hit the remaining word comparison is exactly the comparison
of the two bodies, on the original aliases and their true row lengths. -/
theorem bodies (facts : Facts M) (c : Chart G (axis W) (Update f) F)
    {k : M.N} {r : Bool} (dx : M.upper x (domain W F f)) (dy : M.upper y (domain W F f))
    (tx : Tag f x (cursor (event G k r) x) (absent G))
    (ty : Tag f y (cursor (event G k r) y) (absent G)) :
    Lex W f L (x,cursor (event G k r) x) (y,cursor (event G k r) y) ↔
      G.edge L (Table.key (G:=G) x (program pr_count R (col f x)))
        (Table.key (G:=G) y (program pr_count R (col f y))) := by
  obtain ⟨ex,_,nx⟩ := exhausted facts c dx tx
  obtain ⟨ey,_,ny⟩ := exhausted facts c dy ty
  have hx := memHead W F f c dx tx
  have hy := memHead W F f c dy ty
  rw [←ex,←ey,lexStep facts]
  refine ⟨?_,fun z => .inl ⟨_,_,hx,hy,.inr ⟨rfl,.inr ⟨nx,ny,z⟩⟩⟩⟩
  rintro (⟨a,b,ha,hb,d⟩|⟨s,_⟩)
  · obtain rfl := R5TRBooks.unique facts hx ha
    obtain rfl := R5TRBooks.unique facts hy hb
    exact ((d.resolve_left ((namesPaid W).order.irrefl _ hx.2)).2.resolve_left
      (fun h => nx h.1)).2.2
  exact (nx s.2.1).elim

/-- For a lower hit with no residual parent, no additional route or word
hypothesis is needed to find the strict price difference. -/
theorem absentPrice (facts : Facts M) (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C₀ P₀) H) {k : M.N}
    (family : Family W H (event G (R.S k) false) q)
    (a : Chosen G P₀ (Row W F f C₀ H (event G k true) (stamp G (G.pair q tok))) u)
    (hit : Hit f (event G (R.S k) false) u (absent G))
    (pick : Chosen G P₀ (Row W F f C₀ H (event G (R.S k) false) (absent G)) v) :
    ∃ i j, let r := G.col u i
           let s := G.col v j
           let t' := event G (R.S k) false
           let n := program pr_count R (col f r)
           let m' := program pr_count R (col f s)
           Tag f r (cursor t' r) (absent G) ∧ Ancestor f r s ∧
           cost f r < cost f s ∧ (P₀).lt r s ∧ cursor t' r = n ∧ cursor t' s = m' ∧
           (Lex W f L (r,cursor t' r) (s,cursor t' s) ↔
            G.edge L (Table.key (G:=G) r n) (Table.key (G:=G) s m')) := by
  obtain ⟨i,j,d,e,p,g⟩ := initialHit facts c h family a hit (.inl rfl) pick
  have dx := (a.1.1 i).1.1
  have dy := (pick.1.1 j).1.1
  have z := (pick.1.1 j).2
  exact ⟨i,j,d,e,p,g,(exhausted facts c dx d).1,(exhausted facts c dy z).1,
    bodies facts c dx dy d z⟩

end
end R5TRPrice
