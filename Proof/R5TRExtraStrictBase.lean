import R5TRExtraStartBounds
import R5TRMixedEarlier
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
namespace R5TRExtraStrict
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRFibres R5TRSplit
open R5TRPropagate (Window event starts limit emptyIff)
open R5TRBooks (domain domainAt col)
open R5TRNest (Arrives arrivesSelf arriveNext current_eq pr_walk)
open R5TRSibling (AtName Chain dictionary)
open R5TRExtraStart (Gate)
open R5TRExtraStart.Core.R5TRNeighbors (OldPair)
open R5TRMixed (first moved)
open scoped R5WCode
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {W : Window G} {F : M.F} {x y γ e g : M.R} {s L U i a r : M.N}
local notation "state" => f.p.stateAt s
local notation "one" => R.S R.zero
local notation "adr" => R.M.atIndex U

/-- 只沿物理链回走。与旧表的 walkLog 相同的内部最小数论证，允许两种签发。 -/
theorem walk (facts : Facts M) (log : Chain f s L U) (le : i ≤ L) :
    Arrives R state one (adr L) (adr i) := by
  let P (a) := i ≤ a ∧ Arrives R state one (adr L) (adr a)
  have low : Simple (numCtx M) P := by
    have h := ((num (numId M)).lt (Local.Num.const i)).neg
    rw [R.less] at h
    simp only [not_lt] at h
    refine h.and (exN ?_)
    intro _ _ _ p _ n
    have d := idxLow f (Local.Num.const U) (num (numId M))
    have u := (Local.Num.const (R.pair (R.pair state one) (adr L))).pair G (num n)
    have z := (appLow (R:=R) (program_pr pr_walk) u).eq ((d.comp p).next G)
    unfold Ground.pack Ground.succ at z
    rw [f.p.pack,f.p.succ] at z
    exact z
  obtain ⟨a,⟨b,path'⟩,min'⟩ := leastNumber G low ⟨L,le,arrivesSelf facts _ _ _ _⟩
  have hi : a ≤ L := le_of_not_gt fun u => min' L (by rwa [R.less]) ⟨le,arrivesSelf facts _ _ _ _⟩
  rcases b.eq_or_lt with rfl|b
  · exact path'
  rcases R5TRTrack.view R a with e|⟨t,e⟩
  · rw [e,R.z] at b; exact (not_lt.mpr (R.M.zero i) b).elim
  rw [e,congrFun R.s t] at hi b path' min'
  obtain ⟨c,J,col,first,seen⟩ := log.2 t ((R.M.next _ _).mp hi)
  have now := current_eq R facts col one
  rw [starts R facts,R5TRPropagate.entry,←(firstLaw R facts _).2.2.2,first] at now
  exact (min' t (by rw [R.less]; exact R.M.lt_next _) ⟨R.M.lt_next_iff.mp b,
    arriveNext facts path' now seen⟩).elim

theorem columnAt (d : Static f x) (ex : G.col x G.zero = mother G s r e) :
    program pr_column R (R.pair state r) = R.S (col f x) := by
  obtain ⟨_,_,_,eq,src⟩ := R5TRBooks.source f d
  have tag := (congrArg (fun z => G.col z G.zero) eq).trans (aliasMother G _ _ _ _)
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (ex.symm.trans tag)
  exact src

/-- 上端只需沿母日志可达。输出是原块与上端按实际列号差平移后的整块。 -/
theorem physical (facts : Facts M) (pair : OldPair f γ x y) (dx : Static f x) (dy : Static f y) :
    ∃ s r a e g, G.col x G.zero = mother G s r e ∧ G.col y G.zero = mother G s a g ∧
      program pr_number R a < program pr_number R r ∧
      Before R (first f s r x) (moved R a r (first f s a y)) := by
  obtain ⟨s,L,U,A,j,k,H,i,r,J,E,B,D,V,log,src,lt,l,_,slot,st,_,_,_,_,ex,ey⟩ := pair
  obtain ⟨_,cx,h,old,seen,_⟩ := rootAt facts src lt
  obtain ⟨_,_,c,cut,_⟩ := st
  obtain rfl := R.succ_injective (c.symm.trans cx)
  have diff := (log.record facts).increasing facts _ _ l le_rfl
  have empty : top R (body R (R.M.atIndex U L) H i) = R.zero := by
    by_contra neq
    rw [(firstLaw R facts _).2.2.2,(h.2.1 neq).1,show program pr_rAt R _ = _ from h.1] at cut
    have same := congrArg R.left (R.succ_injective cut)
    rw [R.left_pair,R.left_pair] at same
    exact diff.ne (R.succ_injective same.symm)
  rw [empty] at old
  have pos : R.zero < limit R (body R (R.M.atIndex U L) H i) := by
    refine lt_of_le_of_ne (by rw [R.z]; exact R.M.zero _) ?_
    exact fun t => (emptyIff R facts _ _ _ _ h.1).2 t empty
  have le := (R.M.next _ _).mpr l
  have low := (log.record facts).increasing facts _ _ (R.M.lt_next r) le
  have cmp := R5TRMixed.Sender.model facts (f.p.valid _) cx (columnAt dy ey) pos old slot low seen
    (walk facts log.chain le)
  rw [R.succ_injective (cx.symm.trans (columnAt dx ex))] at cmp
  refine ⟨_,_,_,_,_,ex,ey,?_,cmp⟩
  have step := (preserve R facts R.zero _ _ _ seen).2.1
  rcases le.eq_or_lt with eq|lt
  · rw [eq]; exact step
  exact ((log.record facts).increasing facts _ _ lt le_rfl).trans step

/-- 两份日志等长，末址可以不同。所有会被查到的父址和签名一致。 -/
theorem names (c : Gate f (axis W) F) (pair : OldPair f γ x y)
    (dx : M.upper x (domain W F f)) (k : M.N) (d : M.R) :
    AtName f (G.col x G.zero) k d ↔ AtName f (G.col y G.zero) k d := by
  obtain ⟨s,L,U,A,j,k,H,i,r,J,E,B,D,V,log,_,_,l,rfl,_,_,p,h,last',sig,ex,ey⟩ := pair
  rw [←last'] at ex
  have lx := (R5TRExtraStart.Port.R5TROldColumn.actualLog c dx ex).1.chain
  have ly := (log.prefix ((R.M.next _ _).mpr l) p).chain
  rw [←p.1 _ le_rfl] at ey
  have sigs (m) (hm : m < R.M.S r) : G.col B m = G.col V m := by
    rw [p.2 _ hm]
    rcases R.M.cleave hm with g|rfl
    · exact h.2 _ g
    exact sig
  have same (m) (hm : m < R.M.S r) : R.M.atIndex E m = R.M.atIndex D m :=
    (h.1 m (R.M.lt_next_iff.mp hm)).trans (p.1 _ hm.le).symm
  constructor
  · rintro ⟨_,_,_,_,m,e,_,t,rfl,rfl⟩
    obtain ⟨rfl,_,g⟩ := motherInj (ex.symm.trans e)
    obtain ⟨rfl,rfl,rfl⟩ := dataInj g
    exact ⟨_,_,_,_,m,ey,ly,t,by rw [same m t],(sigs _ t).symm⟩
  rintro ⟨_,_,_,_,m,e,_,t,rfl,rfl⟩
  obtain ⟨rfl,_,g⟩ := motherInj (ey.symm.trans e)
  obtain ⟨rfl,rfl,rfl⟩ := dataInj g
  exact ⟨_,_,_,_,m,ex,lx,t,by rw [same m t],sigs _ t⟩

variable (facts : Facts M)
local notation "D₀" => dictionary W f facts
local notation "time" => event G G.zero false

theorem lookup (c : Gate f (axis W) F) (pair : OldPair f γ x y)
    (dx : M.upper x (domain W F f)) : (D₀).data (G.col x G.zero) = (D₀).data (G.col y G.zero) := by
  apply (R5TRSibling.readOne W f facts _).unique (R5TRSibling.readAll W f facts (G.col x G.zero))
  unfold R5TRSibling.ReadsAll R5TRSibling.Look
  simp only [names c pair dx]
  exact R5TRSibling.readAll W f facts _

/-- 新表域内任意一对旧名。整块的低父号通过实际查名处理，偏移由移动后的列号恢复。 -/
theorem less (c : Gate f (axis W) F) (pair : OldPair f γ x y)
    (dx : M.upper x (domain W F f)) (dy : M.upper y (domain W F f)) :
    R5TRBooks.Less f (R5TRExtraStart.Core.R5TRLastWord.C f W facts) time x y := by
  obtain ⟨sx,wx⟩ := (domainAt ..).mp dx
  obtain ⟨sy,wy⟩ := (domainAt ..).mp dy
  obtain ⟨s,r,a,e,g,ex,ey,small,lt⟩ := physical facts pair sx sy
  have b := R5TRExtraStart.back c
  have left : R5TRExtraOrder.Supported f (G.col x G.zero) r (first f s r x) := by
    rw [ex] at wx ⊢
    exact b.body facts wx (columnAt sx ex) (.inr rfl)
  have right : R5TRExtraOrder.Supported f (G.col y G.zero) a (first f s a y) := by
    rw [ey] at wy ⊢
    exact b.body facts wy (columnAt sy ey) (.inr rfl)
  have movedRight : R5TRExtraOrder.Supported f (G.col x G.zero) r (moved R a r (first f s a y)) := by
    intro i k read low
    obtain ⟨old,h⟩ := R5TRMixed.down facts small read low
    obtain ⟨d,z⟩ := right i k old h
    exact ⟨d,(names c pair dx k d).mpr z⟩
  obtain ⟨u,ux⟩ := R5TRLastWord.readExists D₀ dx (program pr_skip R (col f x))
  obtain ⟨v,vy⟩ := R5TRLastWord.readExists D₀ dy (program pr_skip R (col f y))
  have whole {z d : M.R} {t : M.N} {v : M.R} (h : Static f z)
      (eq : G.col z G.zero = mother G s t d)
      (rd : R5TRLastWord.Reads f D₀ (R5TRPropagate.Table.key (G:=G) z (program pr_skip R (col f z))) v) :
      (D₀).Whole R (G.col z G.zero) t (first f s t z) v := by
    obtain ⟨_,_,_,reprEq,src⟩ := R5TRBooks.source f h
    have tag := (congrArg (fun w => G.col w G.zero) reprEq).trans (aliasMother G _ _ _ _)
    obtain ⟨rfl,rfl,rfl⟩ := motherInj (eq.symm.trans tag)
    rw [eq]
    exact (R5TRLastWord.onSource reprEq src).mp rd
  have vy' := R5TRMixed.movedWord (f:=f) facts small (lookup facts c pair dx) (whole sy ey vy)
  have win := (b.rebase facts wx left movedRight (whole sx ex ux) vy').mp lt
  apply (R5TRExtraStart.atCut facts c dx dy time).mpr
  rw [←R5TRClosed.cursor (f:=f) (facts:=facts)] at ux vy
  exact (R5TRExtraOrder.edge facts ux vy).mpr win
end
end R5TRExtraStrict
