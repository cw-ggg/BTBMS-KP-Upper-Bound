import R5TRPhysicalCoverFit
import R5TRPriceFit
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3200
namespace R5TRPhysicalCover
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRNest
open scoped R5WCode
noncomputable section
variable {M : Model} {G : Ground M} {W : Window G} {F : M.F}
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {f : Frame path R} (facts : Facts M)
open R5TRLastWord (Reads block onSource)
open R5TRPrice (Ancestor Legal)
variable {s r a i j k : M.N} {x y e g u v b : M.R}
local notation "D₀" => frozen W f facts
local notation "time" => event G (R.S k) false
local notation "pos₁" => R5TRBooks.pos f time
local notation "dist" => sub R (program pr_number R r) (program pr_number R a)
local notation "key" => Table.key (G:=G)

theorem whole (hx : M.upper x (domain W F f)) (ex : G.col x G.zero = mother G s r e)
    (ux : Reads f D₀ (key x i) u) :
    (D₀).Whole R (G.col x G.zero) r (block f s r (col f x) i) u := by
  obtain ⟨_,_,_,eq,src⟩ := R5TRBooks.source f ((domainAt W F f _).mp hx).1
  have tag := (congrArg (fun z => G.col z G.zero) eq).trans (aliasMother G _ _ _ _)
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (ex.symm.trans tag)
  rw [ex]
  exact (onSource eq src).mp ux

local notation "X₀" => block f s r (col f x) (pos₁ x)
local notation "Y₀" => block f s a (col f y) (pos₁ y)

theorem Scene.fit (h : Scene W f facts k x y b s r a) : ∃ z, Fits R X₀ Y₀ z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,lx,ly,pre,rfl,rfl,_,_,_,_,_,_,_,_,_,_,_,_,_,
    ⟨_,_,_,le,_,atH,inside⟩,_⟩ := h
  have src := ly.2.2
  rw [pre.1 _ le_rfl] at src
  exact fitBlock facts _ _ atH le inside lx.2.2 src

theorem Scene.upper (c : Chart G (axis W) (Update f) F)
    (h : Scene W f facts k x y b s r a)
    (dx : M.upper x (domain W F f)) (dy : M.upper y (domain W F f))
    (ex : G.col x G.zero = mother G s r e) (ey : G.col y G.zero = mother G s a g)
    (ux : Reads f D₀ (key x (pos₁ x)) u) (vy : Reads f D₀ (key y (pos₁ y)) v) :
    ∃ z w, Fits R X₀ Y₀ z ∧ Legal D₀ w ∧ ¬(D₀).Lt v w ∧
      (∀ i, i < program pr_size R z → G.col w i = G.col v i) ∧
      ∀ i, R5TRPrice.shift G R dist (G.col u (R.S i)) (G.col w (add R (program pr_size R z) i)) := by
  obtain ⟨z,fit⟩ := h.fit facts
  obtain ⟨w,hw,left,right⟩ := R5TRPrice.insertExists (f:=f) facts (R5TRLastWord.mem ux)
    (R5TRLastWord.mem vy) (dist) (program pr_size R z)
  have anc : Ancestor f x y := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,lx,ly,pre,_,_,_,le,hi,_⟩ := h
    refine ⟨_,_,_,_,_,_,_,lx.2.1,lx.1,le.trans_lt hi,pre,?_⟩
    rw [ly.2.1,pre.1 _ le_rfl]
  exact ⟨z,w,fit,hw,anc.fitBound facts c dy ex ey (whole facts dx ex ux)
    (whole facts dy ey vy) (aligns facts fit) left right,left,right⟩
end
end R5TRPhysicalCover
