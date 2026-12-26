import R5TRExtraPropagateScene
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
variable (facts : Facts M)
local notation "D₀" => Core.R5TRFibres.frozen W f facts
local notation "L₀" => Core.R5TRLastWord.L f W facts

theorem cover (c : Gate f (axis W) F) (inside : Interior f x y)
    (p : Core.R5TRNest.SenderPath f k q tok x b y) (dx : M.upper x (domain W F f))
    (dy : M.upper y (domain W F f)) (ty : Core.R5TRBooks.Tag f y (cur y) b)
    (nb : ¬(bare f (x,cur x) ∧ ¬bare f (y,cur y))) {t r a : M.N} {e g u v : M.R}
    (ex : G.col x G.zero = mother G t r e) (ey : G.col y G.zero = mother G t a g)
    (ux : Reads f D₀ (K x (cur x)) u) (vy : Reads f D₀ (K y (cur y)) v) :
    R5TRPrice.Cover D₀ R (sub R (program pr_number R r) (program pr_number R a)) u v := by
  have sc := scene facts c inside p dx dy ty ex ey
  have endPt : ∃ n Y, Above R (f.p.stateAt t) r N a n Y := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,out⟩ := sc
    exact out
  obtain ⟨n,Y,above⟩ := endPt
  obtain ⟨_,_,_,_,ly,fit,st,sl,old⟩ := Core.R5TRCapStep.project (W:=W) facts k x y b t r a sc nb n Y above
    (Core.R5TRPhysicalCover.Scene.fit facts sc)
  have lt := cancel facts above.2 sl (((R5TRLastWord.measure R facts _ _ _ R.zero).2.2.1).trans
    (openingPhase facts R _ _ _ _).symm)
  refine Port.R5TRPhysicalCover.cover facts c p dx dy ex ey ux vy ly fit st lt ?_
  intro t i j e g small early
  obtain ⟨m,u,h⟩ := old t i e (small.trans early)
  obtain ⟨r,origin⟩ := st.reuse (f:=f) facts early ⟨t,g⟩
  obtain ⟨n,v,w⟩ := old r j origin early
  exact ⟨m,n,u,v,h,w⟩

/-- 严格词序只剩非容纳情形，且需排除直接由裸头得出的比较。 -/
theorem comparePath (c : Gate f (axis W) F)
    (p : Core.R5TRNest.SenderPath f k q tok x b y) (dx : M.upper x (domain W F f))
    (dy : M.upper y (domain W F f)) (tx : Core.R5TRBooks.Tag f x (cur x) b)
    (ty : Core.R5TRBooks.Tag f y (cur y) b)
    (side : ¬Interior f x y → ¬(bare f (x,cur x) ∧ ¬bare f (y,cur y)) →
      ∀ u v, Reads f D₀ (K x (cur x)) u → Reads f D₀ (K y (cur y)) v → (D₀).Lt u v) :
    Core.R5TRBooks.Lex W f L₀ (x,cur x) (y,cur y) := by
  have a := Port.R5TRBooks.memHead W F f c dx tx
  have g := Port.R5TRBooks.memHead W F f c dy ty
  by_cases h : bare f (x,cur x) ∧ ¬bare f (y,cur y)
  · exact (Core.R5TRBooks.lexStep facts).mpr (.inl ⟨_,_,a,g,.inr ⟨rfl,.inl h⟩⟩)
  obtain ⟨u,ux⟩ := readExists D₀ dx (cur x)
  obtain ⟨v,vy⟩ := readExists D₀ dy (cur y)
  apply (Core.R5TRBooks.compareAt W f L₀ x _ y _).mp
  apply (Port.R5TRLastWord.onDomain facts c dx dy post).mpr
  apply (Core.R5TRLastWord.onReads facts ux vy).mpr
  by_cases inside : Interior f x y
  · obtain ⟨_,_,_,_,_,_,_,ex,_,_,_,ey⟩ := p.earlier
    exact (cover facts c inside p dx dy ty h ex ey ux vy).strict facts f (R5TRLastWord.mem ux) (R5TRLastWord.mem vy)
  exact side inside h u v ux vy

open R5TRAssembly.Request (allSlots)

/-- 实际发送者之后的第一条边用了全槽签发。记录它和本次旧请求的相对位置。 -/
def Side (f : Frame path R) (q tok x y : M.R) := ∃ s L D A i j E B w τ,
  Core.R5TRNest.Logged f x s L D A ∧ j ≤ i ∧ i < L ∧ G.col A i = stamp G (G.pair q tok) ∧
  G.col A j = stamp G (G.pair (allSlots G w) τ) ∧ Prefix R G j D E A B ∧
  G.col y G.zero = mother G s (R.M.atIndex D j) (R5TRRegistration.data G j E B) ∧
  ¬ ∃ h p T, f.At s (R.M.atIndex D j) h p T ∧
    InHeight R (R.pair (R.M.atIndex D j) h) (R.M.atIndex D (R.M.S j))

include facts in
theorem sideOfNotInterior (c : Gate f (axis W) F)
    (p : Core.R5TRNest.SenderPath f k q tok x b y) (dx : M.upper x (domain W F f))
    (dy : M.upper y (domain W F f)) (no : ¬ Interior f x y) : Side f q tok x y := by
  obtain ⟨s,L,D,A,i,l,hi,eq,_,_,_,_,j,E,B,le,pre,my,_⟩ := p
  have lt := le.trans_lt hi
  obtain ⟨_,a,ha,g⟩ := (domainAt W F f _).mp dx
  obtain ⟨_,t,ht,h⟩ := (domainAt W F f _).mp dy
  rw [my] at h
  rw [l.2.1] at g
  obtain ⟨_,_,⟨_,r,_,_,_,_,_,e,_⟩,_⟩ := R5TRExtraStart.read c ht h
  have j0 : 0 < j := by
    rw [(dataInj (motherInj e).2.2).1]
    exact (R.M.zero r).trans_lt (R.M.lt_next _)
  have before := (Port.R5TRBooks.sorted c a ha _ _ _ _ g j lt).2.2 _ j0
  obtain ⟨⟨u,v,co,first,res⟩,_,_,_,issued⟩ := l.1.2 j lt
  have outside : ¬ ∃ h p T, f.At s (R.M.atIndex D j) h p T ∧
      InHeight R (R.pair (R.M.atIndex D j) h) (R.M.atIndex D (R.M.S j)) := by
    rintro ⟨h,p,T,src,inside⟩
    refine no ⟨_,_,_,_,_,_,_,_,l.2.1,my,?_,src,
      (l.1.record facts).range facts ((R.M.next _ _).mpr lt) inside⟩
    have dst := slot_of_column R facts co (program pr_skip R u)
    rw [←(firstLaw R facts u).2.2.2,first] at dst
    obtain ⟨z,w,d⟩ := f.returned facts src inside (l:=program pr_skip R u) (J:=v) dst res
    have lower := falls path facts s (addr R (R.M.atIndex D j) h)
      (addr R (program pr_relative R (R.pair (R.pair (R.M.atIndex D j) h)
        (R.M.atIndex D (R.M.S j)))) (program pr_skip R u))
    dsimp only at lower
    rw [z,w,d] at lower
    intro bad
    have zero : (readings path).level T = G.zero :=
      (R5TRRank.equations facts G T).1 (bad.trans f.p.zero.symm)
    rw [zero] at lower
    exact G.ar.zero _ (lower rfl)
  rcases issued with ⟨_,free⟩|⟨_,sig,sent|⟨w,τ,_,rfl,_⟩⟩
  · rw [free] at before; exact (R5TRPrice.noFree W before).elim
  · obtain ⟨_,_,_,_,_,_,_,_,_,src,inside⟩ := sent
    exact (outside ⟨_,_,_,src,inside⟩).elim
  exact ⟨_,_,_,_,_,_,_,_,w,τ,l,le,hi,eq,sig,pre,my,outside⟩

theorem Side.ordinary {T : Rows G} (h : Side f q tok x y) (r : Presentation T q) :
    ∃ s L D A i j E B w τ, Core.R5TRNest.Logged f x s L D A ∧ j < i ∧ i < L ∧
      G.col A i = stamp G (G.pair q tok) ∧ G.col A j = stamp G (G.pair (allSlots G w) τ) ∧
      Prefix R G j D E A B ∧ G.col y G.zero = mother G s (R.M.atIndex D j) (R5TRRegistration.data G j E B) := by
  obtain ⟨s,L,D,A,i,j,E,B,w,τ,l,le,hi,eq,sig,pre,my,_⟩ := h
  rcases le.eq_or_lt with rfl|lt
  · obtain rfl := (G.pair_eq (G.pair_eq (eq.symm.trans sig)).2).1
    exact (R5TRLater.Proposal.distinct T w r).elim
  exact ⟨s,L,D,A,i,j,E,B,w,τ,l,lt,hi,eq,sig,pre,my⟩

variable {facts} {a : Port.R5TRAssembly.Start f facts} {u v : M.R}
local notation "tag" => Core.R5TRBooks.Tag f

/-- 两列均是本次换标的真实所选列。只在同一对坐标上测试真实词。 -/
def BareFault (a : Port.R5TRAssembly.Start f facts) (q tok : M.R) := ∃ k u b v i j U V,
  let t := event G (R.S k) false
  let x := G.col u i
  let y := G.col v j
  let X := R5TRBooks.pos f t x
  let Y := R5TRBooks.pos f t y
  let row := Core.R5TRBooks.Row a.W a.F f a.cmp a.H
  let α := stamp G (G.pair q tok)
  Chosen G a.P (row (event G k true) α) u ∧ Core.R5TRBooks.Smallest a.W f t u b ∧
  (names a.W).lt b α ∧ Chosen G a.P (row t b) v ∧ tag x X b ∧ tag y Y b ∧
  InUnion a.W a.H t y ∧ Core.R5TRNest.SenderPath f k q tok x b y ∧
  R5TRPrice.cost f x < R5TRPrice.cost f y ∧ a.P.lt x y ∧
  ¬Interior f x y ∧ Side f q tok x y ∧ ¬(bare f (x,X) ∧ ¬bare f (y,Y)) ∧
  Reads f a.D (K x X) U ∧ Reads f a.D (K y Y) V ∧ ¬a.D.Lt U V

theorem one (tail : a.L = Core.R5TRLastWord.L f a.W facts)
    (price : a.P = R5TRPrice.price f a.W a.F a.w) (fam : a.FamilyAt q)
    (no : ¬ BareFault a q tok) : a.Exit q tok := by
  intro k u b v
  dsimp only
  intro oldPick small lt pick
  obtain ⟨i,hit⟩ := small.1
  obtain ⟨j,sel,g,p,h,paid⟩ := senderPrice (tok:=tok) price fam oldPick lt pick hit
  refine ⟨i,j,hit,paid,?_⟩
  rw [tail]
  have dx := (oldPick.1.1 i).1.1
  have dy := (pick.1.1 j).1.1
  apply comparePath facts a.writes p dx dy hit g
  intro outside nb U V ux vy
  by_contra notLt
  exact no ⟨k,u,b,v,i,j,U,V,oldPick,small,lt,pick,hit,g,sel,p,h,paid,outside,
    sideOfNotInterior facts a.writes p dx dy outside,nb,ux,vy,notLt⟩

theorem oneOfFinal (f : Frame path R) (facts : Facts M) (w : HasW G) (sch : RealClock.Scheme G)
    (fam : (Port.R5TRAssembly.Start.actual f facts w sch).FamilyAt q)
    (no : ¬ BareFault (Port.R5TRAssembly.Start.actual f facts w sch) q tok) :
    (Port.R5TRAssembly.Start.actual f facts w sch).Exit q tok := one rfl rfl fam no
end
end R5TRExtraPropagate
