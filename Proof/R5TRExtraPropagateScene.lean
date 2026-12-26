import R5TRExtraPropagatePrice
set_option autoImplicit false
set_option maxHeartbeats 120000000
set_option maxRecDepth 12000
open R5TRExtraStart
run_elab do
  liftDecls [`R5TRReselectStart.Port.R5TRPrice.exhausted,`R5TRCapStep.project,`R5TRReselectStart.Port.R5TRPhysicalCover.cover,
  `R5TRReselectStart.Port.R5TRNest.atPrefix,`R5TRReselectStart.Port.R5TRNest.Logged.below,
  `R5TRPhysicalCover.shared,`R5TRPhysicalCover.Scene.fit]
namespace R5TRExtraPropagate
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks
open R5TRSibling (AtName Chain dictionary)
open R5TRExtraOrder (Back)
open R5WCode
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {W : Window G} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {F H C : M.F} {q tok p b d t y x : M.R} {i j k : M.N}
  {X : Type} {Γ : Ctx M X}

open R5TRPhysicalCover R5TRNest
variable {s L D a : M.N} {A : M.R} (facts : Facts M)
local notation "post" => event G (R.S k) false
local notation "pos₁" => R5TRBooks.pos f post
local notation "N" => R.S (R.S k)

/-- 宿主中有实际非空槽，所切的源列落在该槽高度内。 -/
def Interior (f : Frame path R) (x y : M.R) := ∃ s r z e g h p T,
  G.col x G.zero = mother G s r e ∧ G.col y G.zero = mother G s z g ∧
  T ≠ R.zero ∧ f.At s z h p T ∧ InHeight R (R.pair z h) r

theorem scene (c : Gate f (axis W) F) (inside : Interior f x y)
    (p : Core.R5TRNest.SenderPath f k q tok x b y) (hx : M.upper x (domain W F f))
    (hy : M.upper y (domain W F f)) (ty : Core.R5TRBooks.Tag f y (pos₁ y) b)
    {r z : M.N} {e g : M.R} (ex : G.col x G.zero = mother G s r e)
    (ey : G.col y G.zero = mother G s z g) : Core.R5TRPhysicalCover.Scene W f facts k x y b s r z := by
  obtain ⟨_,_,_,_,_,h,p₀,T,xx,yy,w,o,inside⟩ := inside
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (xx.symm.trans ex)
  obtain ⟨_,rfl,rfl⟩ := motherInj (yy.symm.trans ey)
  obtain ⟨s',L,D,A,i,l,hi,_,lt,old,seen,target,a,E,B,le,pre,my,travel⟩ := p
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (ex.symm.trans l.2.1)
  obtain ⟨_,rfl,rfl⟩ := motherInj (ey.symm.trans my)
  have bound := le.trans_lt hi
  have ly := Port.R5TRNest.atPrefix c hy pre my
  have src := ly.2.2
  rw [pre.1 _ le_rfl] at src
  have ent₀ := (slot_of_column R facts src h).symm.trans o
  have u : limit R (col f y) ≤ h := le_of_not_gt (fun t => w ((emptyIff R facts _ _ _ _ ent₀).1 t))
  have bn : b ≠ absent G := by
    intro e
    have z := (Port.R5TRPrice.exhausted facts c hy (e ▸ ty)).1
    have hlt := rowLength f facts src o
    rw [R.less,←z,finitePos] at hlt
    exact hlt.not_ge ((min_le_right _ _).trans u)
  obtain ⟨j,J,_,hj,sign,new,_⟩ := target.resolve_left (fun h => bn h.1)
  obtain ⟨j',H,h',sign',ent⟩ := Core.R5TRNest.Logged.tag ly ty bn
  have tag := (pre.2 _ h').symm.trans sign'
  have same : j' = j := by
    have no : ¬(names W).lt b b := (namesPaid W).order.irrefl _ (Port.R5TRBooks.memHead W F f c hy ty).2
    rcases lt_trichotomy j' j with h|h|h
    · exact (no (by simpa only [sign,tag] using
        (Port.R5TRNest.Logged.below l c hx (hj.trans hi) (h'.trans bound)).mpr h)).elim
    · exact h
    exact (no (by simpa only [sign,tag] using
      (Port.R5TRNest.Logged.below l c hx (h'.trans bound) (hj.trans hi)).mpr h)).elim
  subst j'
  unfold idNum at ent
  rw [pre.1 _ h'.le] at ent
  have cur := current_eq R facts src N
  rw [←finitePos f (R.S k) false y] at cur
  have hop := (R5TRNest.extend facts R _ _ _ _ _ _ _).2
    (R5TRNest.extend facts R _ _ _ a a a a).1 (cur.trans ent)
    (Core.R5TRNest.seesEarlier facts l.1 h' bound.le)
  have cut : pos₁ x = N := by
    rw [finitePos,index,min_eq_left]
    rw [congrFun R.s (R.S k)]; exact (R.M.next _ _).mpr lt
  have below : pos₁ y ≤ h := by rw [finitePos]; exact (min_le_right _ _).trans u
  have low := (l.1.record facts).increasing facts _ _ h' bound.le
  exact ⟨L,D,A,i,a,E,B,j,J,H,l,ly,pre,rfl,rfl,h',le,hi,sign,lt,cut,old,seen,travel,new,
    (slot_of_column R facts src _).trans ent,hop,fun _ t => Core.R5TRPhysicalCover.shared facts W l ly bound pre t,
    ⟨h,p₀,T,below,w,o,inside⟩,modelCover facts (f.p.valid _) l.2.2 lt old new low seen travel⟩
end
end R5TRExtraPropagate
