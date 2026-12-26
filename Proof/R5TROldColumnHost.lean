import R5TROldColumnProject
import R5TRCapSupportModel
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3200
namespace R5TROldColumn
open R5TRPhysicalCover R5TRNeighbors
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
local notation "time" => event G G.zero false
local notation "pos₁" => R5TRBooks.pos f time
local notation "dist" => sub R (program pr_number R r) (program pr_number R a)
local notation "key" => Table.key (G:=G)

open R5TRSplit (raw owner)
variable {q tok : M.R}
local notation "X₀" => block f s r (col f x) (pos₁ x)
local notation "Y₀" => block f s a (col f y) (pos₁ y)
local notation "state" => f.p.stateAt s
local notation "N" => R.S R.zero
local notation "cap₀" => capped R state r N a

variable {L D n z : M.N} {A : M.R}

/-- All hypotheses on physical columns for the one-key cut. -/
structure Hosted (f : Frame path R) (x y : M.R) (s r a : M.N) : Prop where
  src : program pr_column R (R.pair (f.p.stateAt s) r) = R.S (col f x)
  dst : program pr_column R (R.pair (f.p.stateAt s) a) = R.S (col f y)
  cut : R5TRBooks.pos f time x = R.S R.zero
  limitAt : R.S R.zero ≤ limit R (col f x)
  term : ∃ q B, f.At s r (R.S R.zero) q B
  inside : ∃ h p H, R5TRBooks.pos f time y ≤ h ∧ f.At s a h p H ∧ InHeight R (R.pair a h) r

include facts
theorem oldSupport (c : Chart G (axis W) (Update f) F) (p : OldPair f b x y)
    (dy : M.upper y (domain W F f)) (ey : G.col y G.zero = mother G s a g) :
    ∃ L D A, Logged f y s L D A ∧ Support R L D a Y₀ := by
  obtain ⟨_,_,_,_,_,_,_,_,i,_,_,_,_,_,_,_,_,_,_,_,_,pre,_,_,_,_,eq⟩ := p
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (ey.symm.trans eq)
  have ly := atPrefix c dy pre eq
  have pos : R.zero < R.M.S i := by rw [R.z]; exact (R.M.zero _).trans_lt (R.M.lt_next _)
  have sk : program pr_skip R (col f y) ≤ pos₁ y := by
    rw [finitePos,Ground.zero,f.p.zero,starts R facts]
  refine ⟨_,_,_,ly,?_⟩
  rw [←pre.1 _ le_rfl]
  intro t n read old
  obtain ⟨j,h,eq,_⟩ := R5TRCapSupport.blockIndex facts ly.1 pos ly.2.2 sk read old
  exact ⟨j,h,eq⟩

open R5TRSplit (count body rootAt addrAt top)
open OneY.PairPTO OneY.PairPTO.Calibration GapStudy.ThreeSort.Arithmetic
open R5WCode Encodable Denumerable
variable {H : M.N}

theorem positiveHeight (l : i < count R a H) : H ≠ R.zero := by
  intro e
  have lt := (R5TRSplit.laws R facts _ _ _ i).1 l
  have z : R5TRSplit.width R R.zero = R.zero :=
    transfer facts R (P:=fun T _ => R5TRSplit.width T T.zero = T.zero)
      (by unfold R5TRSplit.width; track_pr) (by intro _; unfold R5TRSplit.width; action_std; rfl) R.zero
  have t := lt.1
  rw [e,z,R.z] at t
  exact (not_lt.mpr (R.M.zero _) t)

/-- The original log may have a different tail. To find a retained
height use the actual write of the offered mother. -/
theorem hosting (c : Chart G (axis W) (Update f) F) (t : G.edge (tokens W F) q tok)
    (loc : Located f q u x) (p : OldPair f b x y)
    (ex : G.col x G.zero = mother G s r e) (ey : G.col y G.zero = mother G s a g)
    (dst : program pr_column R (R.pair (f.p.stateAt s) a) = R.S (col f y)) :
    ∃ h p H, pos₁ y ≤ h ∧ f.At s a h p H ∧ InHeight R (R.pair a h) r := by
  obtain ⟨_,L,U,A,j,k,H,i,l,_,_,_,_,_,log,src,lt,link,_,_,_,_,_,_,_,dx,dy⟩ := p
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (ex.symm.trans dx)
  obtain ⟨_,rfl,rfl⟩ := motherInj (ey.symm.trans dy)
  obtain ⟨inside,_,_,_,seen,_⟩ := rootAt facts src lt
  have bound : pos₁ y ≤ limit R (col f y) := by rw [finitePos]; exact min_le_right _ _
  rcases ((R.M.next _ _).mpr link).eq_or_lt with eq|short
  · rw [eq] at dst ⊢
    refine ⟨_,_,_,bound.trans (le_of_not_gt ?_),src,inside⟩
    exact fun z => positiveHeight facts lt ((emptyIff R facts _ _ _ _
      ((slot_of_column R facts dst _).symm.trans src)).1 z)
  obtain ⟨z,_,_,_,_,_,_,_,_,off,src',lt',_,ex',_⟩ := loc
  obtain ⟨rfl,addr,rfl⟩ := motherInj (ex'.symm.trans dx)
  obtain rfl := sameMother facts src' lt' src lt addr
  obtain ⟨tag,⟨ht,write⟩,_⟩ := ((tokenAt W F _ _).mp t).1 z
  rw [off,name,(Rows.fields _ _ _).2] at write
  obtain ⟨_,K,D,V,old,g⟩ := chartRegistered c ht write
  obtain ⟨rfl,tip,rfl⟩ := motherInj g
  obtain ⟨rfl,pathEq⟩ := samePath facts log old tip
  rw [tip] at write seen ⊢
  rw [pathEq _ short.le] at dst ⊢
  obtain ⟨col',colAt⟩ := (old.live facts).2.2
  have dom := (domainAt W F f _).mpr
    ⟨⟨_,_,_,_,rfl,colAt⟩,tag,ht,by rw [aliasMother]; exact write⟩
  have h' := atPrefix c dom (D:=D) (A:=V) (E:=D) (B:=V) (i:=L)
    ⟨fun _ _ => rfl,fun _ _ => rfl⟩ (aliasMother ..)
  obtain ⟨p,w,T,le,_,atH,mem⟩ := retained facts c dom h' (R.M.lt_next l) short dst
  exact ⟨p,w,T,bound.trans le,atH,(preserve R facts _ _ _ _ seen).2.2 mem⟩

theorem hosted (c : Chart G (axis W) (Update f) F) (t : G.edge (tokens W F) q tok)
    (loc : Located f q u x) (p : OldPair f b x y)
    (dx : M.upper x (domain W F f)) (dy : M.upper y (domain W F f))
    (ex : G.col x G.zero = mother G s r e) (ey : G.col y G.zero = mother G s a g) :
    Hosted f x y s r a := by
  obtain ⟨_,_,_,_,_,eq,src⟩ := logged c dx
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (ex.symm.trans eq)
  obtain ⟨_,_,_,_,_,eq',dst⟩ := logged c dy
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (ey.symm.trans eq')
  have host := hosting facts c t loc p ex ey dst
  obtain ⟨_,L,U,A,j,k,H,i,l,_,_,_,_,_,log,src',lt,link,_,slot,st,_,_,_,_,dx',_⟩ := p
  obtain ⟨rfl,eqr,_⟩ := motherInj (eq.symm.trans dx')
  rw [eqr] at src host ⊢
  obtain ⟨_,cx,head',_⟩ := rootAt facts src' lt
  have same := R.succ_injective (cx.symm.trans src)
  obtain ⟨_,_,cx',cut,_⟩ := st
  obtain rfl := R.succ_injective (cx'.symm.trans cx)
  have empty : top R (body R (R.M.atIndex U L) H i) = R.zero := by
    by_contra neq
    rw [(firstLaw R facts _).2.2.2,(head'.2.1 neq).1,show program pr_rAt R _ = _ from head'.1] at cut
    have h := congrArg R.left (R.succ_injective cut)
    rw [R.left_pair,R.left_pair] at h
    exact ((log.record facts).increasing facts _ _ link le_rfl).ne (R.succ_injective h.symm)
  have pos : R.zero < limit R (col f x) := by
    rw [←same]
    exact lt_of_le_of_ne (by rw [R.z]; exact R.M.zero _)
      (fun t => (emptyIff R facts _ _ _ _ head'.1).2 t empty)
  have bound : R.S R.zero ≤ limit R (col f x) := by rw [R.s]; exact (R.M.next _ _).mpr pos
  exact ⟨src,dst,by rw [finitePos,Ground.zero,f.p.zero,index,min_eq_left bound],bound,⟨_,_,slot⟩,host⟩

theorem Hosted.fit (h : Hosted f x y s r a) : ∃ z, Fits R X₀ Y₀ z := by
  obtain ⟨_,_,_,le,atH,inc⟩ := h.inside
  exact fitBlock facts _ _ atH le inc h.src h.dst
end
end R5TROldColumn
