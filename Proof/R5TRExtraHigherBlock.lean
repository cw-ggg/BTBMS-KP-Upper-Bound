import R5TRExtraHigherScan
set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 6500
namespace R5TRExtraHigher
open scoped R5WCode
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame R5TRReadback
open R5TRHigher R5TRHigher.Join R5TRRegistration R5TRPropagate R5TRFibres R5TRTrack
open R5TRBooks (domain domainAt names namesPaid col notAbsent absent)
open R5TRExtraStart
open Port.R5TRAssembly (Start Program)
open Port.R5TRAdvance
open Port.R5TRBooks (memHead earlierName refMem)
open Core.R5TRPrice (Ancestor)
open Core.R5TRNest (Logged seesEarlier)
open Core.R5TRBooks (Tag)
open R5TRAdvance (Parent Aim pointed)
open R5TRAdvanceCover (RouteGoal PathAt Reached)
open Core.R5TRAdvanceCover (canReach readMother followed conserved)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {s : Stage G} {u : Program.State a s}
  {n : ℕ} {r t b x y v q tok z e A : M.R} {l D L i j k : M.N}
local notation "pg" => u.r.p
local notation "j₀" => u.r.p.cursor.atCut t x
local notation "j₁" => u.r.p.cursor.atCut r x
local notation "atR" => u.r.p.cursor.atCut r
local notation "K" => Table.key (G:=G)
open R5TRSplit (owner raw)
open R5TRMixed (moved)
open R5TRLastWord (block Reads)
open Core.R5TRPhysicalCover (whole)
open Port.R5TRNest (atPrefix)
variable {g U V : M.R} {X Y : M.N}

/-- 域中记录必有一次真实的扩展，故其物理链长度为正。 -/
theorem positive (dx : M.upper x (domain a.W a.F f)) (lx : Logged f x l L D A) : R.zero < L := by
  obtain ⟨_,β,hβ,w⟩ := (domainAt ..).mp dx
  rw [lx.2.1] at w
  obtain ⟨_,_,⟨_,i,_,_,_,_,_,eq,_⟩,_⟩ := R5TRExtraStart.read a.writes hβ w
  rw [(dataInj (motherInj eq).2.2).1,R.z]
  exact (R.M.zero i).trans_lt (R.M.lt_next _)

/-- 两个游标只须越过各自删去的首槽。比较在同一实写链上回到冻结词。 -/
theorem blockLt (anc : Ancestor f x y) (dx : M.upper x (domain a.W a.F f))
    (dy : M.upper y (domain a.W a.F f))
    (ex : G.col x G.zero = mother G l X e) (ey : G.col y G.zero = mother G l Y g)
    (sx : program pr_skip R (col f x) ≤ i) (sy : program pr_skip R (col f y) ≤ j)
    (lt : Before R (block f l X (col f x) i) (moved R Y X (block f l Y (col f y) j)))
    (ux : Reads f a.D (K x i) U) (vy : Reads f a.D (K y j) V) : a.D.Lt U V := by
  have wx := whole facts dx ex ux
  have wy := Port.R5TRBoundary.recolumn (a:=a) anc dy ex ey (whole facts dy ey vy)
  have nums := anc.numbers facts ex ey
  obtain ⟨_,L,D,A,r,E,B,mx,log,h,pre,my⟩ := anc
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (ex.symm.trans mx)
  obtain ⟨_,rfl,rfl⟩ := motherInj (ey.symm.trans my)
  have lx := atPrefix a.writes dx (i:=L) (D:=D) (A:=A) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ mx
  have ly := atPrefix a.writes dy pre my
  apply Port.R5TRPhysicalCover.ending facts a.writes dx lx wx wy lt
  intro t u v left right less old
  obtain ⟨m,hm,hm',_⟩ := Core.R5TRCapSupport.blockIndex facts lx.1 (positive (a:=a) dx lx)
    lx.2.2 sx left (less.trans old)
  obtain ⟨old',read⟩ := R5TRBoundary.unraise facts nums old right
  rw [←pre.1 _ le_rfl] at read old'
  obtain ⟨n,hn,hn',_⟩ := Core.R5TRCapSupport.blockIndex facts ly.1 (positive (a:=a) dy ly)
    ly.2.2 sy read old'
  rw [pre.1 _ hn.le] at hn'
  exact ⟨m,n,hm,hn.trans h,hm',hn'⟩
end
end R5TRExtraHigher
