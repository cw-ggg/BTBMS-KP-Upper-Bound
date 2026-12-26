import R5TRAssemblyRequest
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
namespace R5TRAssembly
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRHigher R5TRBooks
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {W : Window G} {F H L S : M.F} {P : Axis M} {facts : Facts M} {n : ℕ} {q tok : M.R}
namespace Page
variable (a : Start f facts) (p : Page G)

def naked : Page G := ⟨old G,R5TRPropagate.paid G a.w,fun x => M.upper x (domain a.W a.F f),
  fun x => Simple.elem x (Term.const _),⟨pos f,fun t y => posLow f t y⟩,selected a.W a.H⟩

theorem nakedAt (s x : M.R) : (naked a).XAt s x ↔ BeforeCut a.W a.F f a.H s x := by
  simp only [XAt,naked,BeforeCut,selectedAt]

theorem nakedRow (s b : M.R) : (naked a).row a s b = Row a.W a.F f a.cmp a.H s b :=
  axisEq (fun x => and_congr (nakedAt a s x) Iff.rfl) (fun _ _ => Iff.rfl)

theorem nakedSound : (naked a).Sound a := by
  refine ⟨fun _ h => h,?_,?_⟩
  · intro s hs x t
    exact ⟨(nakedAt a s x).mpr (selectedBefore a.chart hs t),
      chosenTag a.chart hs ((selectedAt a.W a.H _ _).mp t)⟩
  intro s hs b v u r ok i
  rw [nakedRow] at r
  refine (selectedAt a.W a.H _ _).mpr ⟨_,v,
    (R5TRBooks.read a.chart hs v _).mpr ⟨?_,u,r,i,rfl⟩⟩
  rcases ok with h|⟨q,t,rfl,k,fam⟩
  · exact .inr (fun d m l => by have e := h d m l; rw [nakedRow] at e; exact e)
  refine .inl (keepNow a.w a.writes a.chart k hs ?_)
  intro j
  obtain ⟨x,y,z⟩ := fam j
  exact ⟨_,y,(selectedAt a.W a.H _ _).mp z⟩

def Total := ∀ s, p.axis.has s → ∀ x, p.XAt s x → ∃ b, (names a.W).has b ∧ Tag f x (p.cursor.atCut s x) b

theorem nakedTotal : (naked a).Total a := fun s hs x h =>
  R5TRBooks.total facts a.writes a.chart a.nest hs ((nakedAt a s x).mp h)

def raw : Pools G :=
  ⟨graph G (E:=p.XAt) (fun s x => p.xLow (real s) (real x)),(p.fibre a (absent G)).relation⟩

def named (z b : M.R) := let x := G.col z G.one
  Tag f x (p.cursor.atCut (G.col z G.zero) x) b

theorem namedLow : Binary (M:=M) (p.named (f:=f)) := by
  intro _ _ _ _ z b
  have x := G.col_def (real z) (Local.Num.const G.one)
  exact tagLow f x (p.cursor.low (G.col_def (real z) (Local.Num.const _)) x) (real b)

theorem rawAt (s x : M.R) : ((p.raw a).row s).has x ↔ p.XAt s x :=
  graphAt G (E:=p.XAt) (fun s x => p.xLow (real s) (real x)) s x

theorem cmpAt (s x y : M.R) : ((p.raw a).row s).lt x y ↔ p.cmp a s x y := by
  change ((p.fibre a (absent G)).row s).lt x y ↔ _
  rw [fibreAt]; rfl

variable {p a} (g : p.Sound a)
include g in
def initial : R5TRTerminal.Initial G where
  cuts := p.axis
  signs := names a.W
  tie := a.P
  X := p.raw a
  names := graph G (E:=p.named (f:=f)) (p.namedLow (f:=f))
  clock := p.paid
  order := namesPaid a.W
  fixed := a.price.paid
  support := fun _ _ _ h => a.price.support _ (g.source _ ((p.rawAt a _ _).mp h).1)

local notation "D" => initial g

theorem markAt (s x b : M.R) : (D).mark s x b ↔ Tag f x (p.cursor.atCut s x) b := by
  refine (graphAt G (E:=p.named (f:=f)) (p.namedLow (f:=f)) (G.pair s x) b).trans ?_
  rw [named,(R5TRBooks.sides G s x).1,(R5TRBooks.sides G s x).2]

theorem rowAt (s b : M.R) : (D).fullRow s b = p.row a s b :=
  axisEq (fun _ => and_congr (p.rawAt a _ _) (markAt g _ _ _)) (p.cmpAt a s)

theorem priority (t : p.Total a) : (D).Priority := by
  have l := letters a.W a.F f facts a.w a.L a.H a.P (absent G) a.writes a.price.paid a.tails
  have domain {s x} (v : ((D).X.row s).has x) := g.source x ((p.rawAt a s x).mp v).1
  constructor
  · exact fun _ _ _ v _ e => (memHead a.W a.F f a.writes (domain v) ((markAt g _ _ _).mp e)).2
  intro s hs x y b u v cmp mark
  obtain ⟨c,h,z⟩ := t s hs y ((p.rawAt a _ _).mp v)
  have tag := (markAt g _ _ _).mp mark
  have hb := (memHead a.W a.F f a.writes (domain u) tag).2
  refine ⟨_,(markAt g _ _ _).mpr z,?_⟩
  rcases (namesPaid a.W).order.tri _ _ h hb with lt|eq|lt
  · exact .inr lt
  · exact .inl eq
  have named := tagAt a.W a.F f a.w a.cmp a.H a.P (absent G)
  exact (l.asymm y x _ _ (domain v) (domain u) ((p.cmpAt a _ _ _).mp cmp)
    (l.priority x y _ _ b c (domain u) (domain v) ((named _ _ _).mpr tag) ((named _ _ _).mpr z) lt)).elim

variable (p a)
def Prev (t s : M.R) := p.axis.has t ∧ p.axis.lt t s ∧
  ∀ j, p.axis.has j → p.axis.lt j s → j = t ∨ p.axis.lt j t

def Stable := ∀ s, p.axis.has s → (¬ ∃ t, p.Prev t s) → ∀ j, p.axis.has j → p.axis.lt j s →
  ∀ x y, p.XAt s x → p.XAt s y → ∃ k, p.axis.has k ∧ (j = k ∨ p.axis.lt j k) ∧ p.axis.lt k s ∧
    p.cursor.atCut k x = p.cursor.atCut s x ∧ p.cursor.atCut k y = p.cursor.atCut s y

def Adjacent := ∀ s t, p.axis.has s → p.Prev t s → ∀ b x y, p.XAt s x → p.XAt s y →
  Tag f x (p.cursor.atCut t x) b → Tag f y (p.cursor.atCut t y) b → p.cmp a t y x →
  (∃ c, Tag f x (p.cursor.atCut s x) c ∧ (c = b ∨ (names a.W).lt c b)) ∧ p.cmp a s y x

variable {p a}
theorem preserve (t : p.Stable) (d : p.Adjacent a) : (D).Preserve := by
  rintro s hs i b x y ⟨j,hj,l,o⟩
  have pair (k) (hk : p.axis.has k) (jk : j = k ∨ p.axis.lt j k) (ks : p.axis.lt k s) :
      G.edge p.marks k x ∧ G.edge p.marks k y ∧ Tag f x (p.cursor.atCut k x) b ∧
      Tag f y (p.cursor.atCut k y) b ∧ p.cmp a k y x := by
    obtain ⟨q,⟨hb,u,v⟩,rfl,rfl⟩ := o k hk jk ks
    rw [rowAt] at u
    have first : p.First a k b := fun z hz e => by rw [←rowAt g]; exact v _ hz e
    have mark := g.picks _ hk _ hb _ u (.inl first)
    exact ⟨mark _,mark _,(u.1.1 _).2,(u.1.1 _).2,u.1.2 i⟩
  have active (z : M.R) (v : ∀ k, p.axis.has k → (j = k ∨ p.axis.lt j k) → p.axis.lt k s →
      G.edge p.marks k z) : p.XAt s z := by
    have m := (g.prev j hj _ (v _ hj (.inl rfl) l)).1
    refine ⟨m.1,?_⟩
    intro k hk ks
    rcases p.paid.order.tri _ _ hk hj with lt|rfl|lt
    · exact m.2 _ hk lt
    · exact v _ hk (.inl rfl) ks
    exact v _ hk (.inr lt) ks
  have dx := active x fun _ h e r => (pair _ h e r).1
  have dy := active y fun _ h e r => (pair _ h e r).2.1
  have step : (∃ c, Tag f x (p.cursor.atCut s x) c ∧ (c = b ∨ (names a.W).lt c b)) ∧ p.cmp a s y x := by
    by_cases adj : ∃ k, p.Prev k s
    · obtain ⟨k,v⟩ := adj
      obtain ⟨_,_,u,w,r⟩ := pair _ v.1 (v.2.2 _ hj l) v.2.1
      exact d s k hs v b x y dx dy u w r
    obtain ⟨k,h,e,m,ex,ey⟩ := t s hs adj j hj l x y dx dy
    obtain ⟨_,_,tag,_,cmp⟩ := pair k h e m
    unfold Page.cmp at cmp ⊢
    rw [ex] at tag
    rw [ex,ey] at cmp
    exact ⟨⟨_,tag,.inl rfl⟩,cmp⟩
  obtain ⟨⟨c,tag,h⟩,cmp⟩ := step
  exact ⟨⟨(p.rawAt a _ _).mpr dx,c,(markAt g _ _ _).mpr tag,h⟩,(p.cmpAt a _ _ _).mpr cmp⟩

include g in
theorem survives (t : p.Total a) (z : p.Stable) (d : p.Adjacent a)
    (v : ∀ s, p.axis.has s → (¬∃ j, p.axis.has j ∧ p.axis.lt j s) →
      ∃ b, (names a.W).has b ∧ Bad G (p.row a s b)) {s} (hs : p.axis.has s) :
    ∃ b, (names a.W).has b ∧ Bad G (p.row a s b) := by
  obtain ⟨b,q,h,u,_⟩ := (D).leastAt a.w (priority g t) (preserve g z d) (fun x hx n => by
    obtain ⟨b,k,r⟩ := v _ hx n
    exact ⟨b,k,by rw [rowAt]; exact r⟩) hs
  rw [rowAt] at u
  exact ⟨b,h,q,u.1⟩
end Page
end
end R5TRAssembly
