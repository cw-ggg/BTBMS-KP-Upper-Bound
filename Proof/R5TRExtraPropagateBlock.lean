import R5TRExtraPropagateModel
import R5TRExtraPropagateOne
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9000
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
  {F H C : M.F} {q tok p b d t y x s : M.R} {i j k : M.N}
  {X : Type} {Γ : Ctx M X}

open R5TRExtraStart
open R5TRPhysicalCover R5TRNest
open R5TRLastWord (Reads readExists)
local notation "post" => event G (R.S k) false
local notation "cur" => R5TRBooks.pos f post
local notation "N" => R.S (R.S k)
local notation "K" => Table.key (G:=G)
open R5TRMixed (moved)
open R5TRLastWord (block)

/-- 源列和所选发送者均按真实裸前缀切。没有剩余父号也可用同一截帽。 -/
theorem senderBlock (facts : Facts M) (c : Gate f (axis W) F)
    (p : Core.R5TRNest.SenderPath f k q tok x b y) (dx : M.upper x (domain W F f))
    (dy : M.upper y (domain W F f)) (ty : Core.R5TRBooks.Tag f y (cur y) b)
    {l r z : M.N} {e g : M.R} (ex : G.col x G.zero = mother G l r e)
    (ey : G.col y G.zero = mother G l z g) :
    Before R (block f l r (col f x) (cur x)) (moved R z r (block f l z (col f y) (cur y))) := by
  obtain ⟨s',L,D,A,i,lx,hi,_,lt,old,seen,target,a,E,B,le,pre,my,⟨n,travel⟩⟩ := p
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (ex.symm.trans lx.2.1)
  obtain ⟨_,rfl,rfl⟩ := motherInj (ey.symm.trans my)
  have bound := le.trans_lt hi
  have ly := Port.R5TRNest.atPrefix c dy pre my
  have src := ly.2.2
  rw [pre.1 _ le_rfl] at src
  have cut : cur x = N := by
    rw [finitePos,index,min_eq_left]
    rw [congrFun R.s (R.S k)]; exact (R.M.next _ _).mpr lt
  have atY : cur y = N ∧ ¬limit R (col f y) < N ∨
      cur y = limit R (col f y) ∧ limit R (col f y) < N := by
    rw [finitePos,index]
    rcases lt_or_ge (limit R (col f y)) N with h|h
    · exact .inr ⟨min_eq_right h.le,h⟩
    exact .inl ⟨min_eq_left h,not_lt.mpr h⟩
  rw [cut]
  rcases target with ⟨_,endX⟩|⟨j,J,_,hj,sign,new,_⟩
  · exact Native.model (q:=R.zero) (J:=R.zero) facts (f.p.valid _) lx.2.2 src lt old
      (.inl ((slot_of_column R facts lx.2.2 _).trans endX)) seen travel atY
  have bn : b ≠ absent G := by
    obtain ⟨_,β,hβ,w⟩ := (domainAt ..).mp dx
    rw [lx.2.1] at w
    exact notAbsent W (sign ▸ (Port.R5TRBooks.sorted c β hβ _ _ _ _ w j (hj.trans hi)).1)
  obtain ⟨j',H,h',sign',_⟩ := Core.R5TRNest.Logged.tag ly ty bn
  have tag := (pre.2 _ h').symm.trans sign'
  have same : j' = j := by
    have no : ¬(names W).lt b b := (namesPaid W).order.irrefl _ (Port.R5TRBooks.memHead W F f c dy ty).2
    rcases lt_trichotomy j' j with h|h|h
    · exact (no (by simpa only [sign,tag] using
        (Port.R5TRNest.Logged.below lx c dx (hj.trans hi) (h'.trans bound)).mpr h)).elim
    · exact h
    exact (no (by simpa only [sign,tag] using
      (Port.R5TRNest.Logged.below lx c dx (h'.trans bound) (hj.trans hi)).mpr h)).elim
  subst j'
  have low := (lx.1.record facts).increasing facts _ _ h' bound.le
  exact Native.model facts (f.p.valid _) lx.2.2 src lt old (.inr ⟨new,low⟩) seen travel atY
end
end R5TRExtraPropagate
