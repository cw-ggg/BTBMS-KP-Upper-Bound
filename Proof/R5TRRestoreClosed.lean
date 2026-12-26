import R5TRJoinedPools
import R5TRRestoreBody
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TRRestore
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open R5TRSplit
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window)
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) {D : Frozen G}
  {W : Window G} {F : M.F} {p q x y : M.R} {n : ℕ} {i a H b J j l r k s t d z : M.N}

open R5TRNeighbors
open R5TRPropagate (event limit Table)
variable {f} {tok u v γ α β : M.R}
open R5TRBooks (domain domainAt pos compareAt Lex)
open R5TRLastWord (Reads)
variable (facts : Facts M)
local notation "A" => frozen W f facts
local notation "tag₁" => stamp G (G.pair q tok)
local notation "start₀" => event G G.zero false
local notation "C₁" => R5TRLastWord.C f W facts
local notation "L₁" => R5TRLastWord.L f W facts

open R5TRJoined (closed)
open R5TRLastWord (strip trail)

theorem closedRead (c : Chart G (axis W) (Update f) F) (token : G.edge (tokens W F) q tok)
    (past : ¬Current G (price G x)) (site : Site f A W F q tok x u) (loc : Located f q u v)
    (dom : (closed f).has v) :
    ∃ s b y z, R5TRJoined.root G v = R5TRClosed.record G s b ∧ Closed f s b ∧
      Aligned R A tag₁ x y ∧ G.col y (R.S R.zero) = stop G ∧
      (A).Whole R (stop G) R.zero (R5TRClosed.key R (f.p.stateAt s) b) z ∧
      ∀ t, G.col y (R.S (R.S t)) = G.col z t := by
  obtain ⟨s,a,j,p,k,H,i,src,l,key,prev,_,d,eq⟩ := oldSource facts token past site loc
  let b := addrAt R a j H i
  have root := R5TRJoined.rootAt eq
  have cl : Closed f s b := R5TRClosed.closedAt.mp (root ▸ dom.1)
  obtain ⟨E,B,log,tip⟩ := beginLog f cl
  let recd := mother G s b (data G 0 E B)
  have reg : Registered f recd := ⟨s,0,E,B,log,by rw [tip]⟩
  have nm : Names f tag₁ (mother G s a p) recd a := by
    rintro _ _ ⟨_,_,_,_,o,u,_,h,_⟩
    have w := (dataInj (motherInj u).2.2).1
    exact ((R.M.zero o).not_gt (h.trans_eq w.symm)).elim
  obtain ⟨y,w,_⟩ := (A).existsWhole R recd b (cropped R a H i)
  obtain ⟨z,g,_⟩ := (A).existsWhole R (stop G) R.zero (R5TRClosed.key R (f.p.stateAt s) b)
  obtain ⟨t,h⟩ := closedBody facts cl src l w g
  exact ⟨s,b,y,z,root,cl,aligned facts c prev (stamped W _) nm src l key reg ⟨_,rfl⟩ w,t,g,h⟩

theorem closedRestores (c : Chart G (axis W) (Update f) F) (token : G.edge (tokens W F) q tok)
    (past : ¬Current G v) : Restores f A W F q tok v (closed f) := by
  intro a b t u x y eq eq' l r loc loc' hx hy i win
  obtain ⟨s,h,v₁,w₁,rx,cx,ax,zx,gx,ex⟩ := closedRead facts c token (eq.symm ▸ past) l loc hx
  obtain ⟨p,d,v₂,w₂,ry,cy,ay,zy,gy,ey⟩ := closedRead facts c token (eq'.symm ▸ past) r loc' hy
  obtain ⟨o,_,w⟩ := wins (f:=f) (hasColors facts l) (eq.trans eq'.symm) win (stamped W (G.pair q tok)) ax ay
  change (R5TRClosed.pool f).lt (R5TRJoined.root G x) (R5TRJoined.root G y)
  rw [rx,ry]
  apply (R5TRClosed.compareAt f cx cy).mpr
  apply before (f:=f) facts gx gy
  have op : (A).alphabet.has (G.col v₁ R.zero) := by rw [ax.1]; exact .inr ⟨_,.inl ⟨_,rfl,rfl⟩,rfl⟩
  have cl : (A).alphabet.has (G.col v₁ (R.S R.zero)) := by rw [zx]; exact .inl ⟨_,rfl,rfl⟩
  have h₀ := (trail (D:=A) R).mp (show (A).Lt v₁ v₂ from ⟨_,w⟩)
  have h₁ := (strip (D:=A) (U:=G.col v₁) (V:=G.col v₂) R (ax.1.trans ay.1.symm) op).mp h₀
  have h₂ := (strip (D:=A) (U:=fun n => G.col v₁ (R.S n)) (V:=fun n => G.col v₂ (R.S n)) R
    (zx.trans zy.symm) cl).mp h₁
  rw [trail R]
  simpa only [ex,ey] using h₂
end
end R5TRRestore
