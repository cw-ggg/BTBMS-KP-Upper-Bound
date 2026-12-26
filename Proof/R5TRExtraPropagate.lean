import R5TRExtraHigherBlock
import R5TRExtraPropagateBlock
import R5TRExtraPropagateRoute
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
variable {facts : Facts M} {a : Port.R5TRAssembly.Start f facts} {U V : M.R}

/-- 真实发送路径上，严格比较不要求有父或槽高包含。 -/
theorem senderLt (p : Core.R5TRNest.SenderPath f k q tok x b y)
    (dx : M.upper x (domain a.W a.F f)) (dy : M.upper y (domain a.W a.F f))
    (ty : Core.R5TRBooks.Tag f y (cur y) b)
    (ux : R5TRLastWord.Reads f a.D (K x (cur x)) U) (vy : R5TRLastWord.Reads f a.D (K y (cur y)) V) :
    a.D.Lt U V := by
  have anc : Core.R5TRPrice.Ancestor f x y := p.earlier
  obtain ⟨_,_,_,_,_,_,_,ex,_,_,_,ey⟩ := p.earlier
  have lt := senderBlock facts a.writes p dx dy ty ex ey
  exact R5TRExtraHigher.blockLt (a:=a) anc dx dy ex ey (R5TRCapSupport.skipped facts x)
    (R5TRCapSupport.skipped facts y) lt ux vy

theorem noBareFault (a : Port.R5TRAssembly.Start f facts) (q tok : M.R) : ¬BareFault a q tok := by
  rintro ⟨k,u,b,v,i,j,U,V,oldPick,_,_,pick,_,ty,_,p,_,_,_,_,_,ux,vy,no⟩
  exact no (senderLt (a:=a) p (oldPick.1.1 i).1.1 (pick.1.1 j).1.1 ty ux vy)

theorem exit (tail : a.L = Core.R5TRLastWord.L f a.W facts)
    (price : a.P = R5TRPrice.price f a.W a.F a.w) (fam : a.FamilyAt q) : a.Exit q tok :=
  one tail price fam (noBareFault a q tok)

variable (f facts) (w : HasW G) (sch : RealClock.Scheme G)
local notation "A" => Port.R5TRAssembly.Start.actual f facts w sch

theorem actualExit (fam : (A).FamilyAt q) : (A).Exit q tok := exit rfl rfl fam

theorem bareCheck : BareCheck f facts w sch :=
  fun _ _ _ _ _ h _ => actualExit f facts w sch h.family
end
end R5TRExtraPropagate
