import R5TRAssemblyFirst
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

open R5TRHigher.Join
variable {X : Type} {Γ : Ctx M X} {s b x : M.R}

structure Cursor (G : Ground M) where
  atCut : M.R → M.R → M.N
  low : ∀ {Y : Type} {Δ : Ctx M Y} {i y}, Real Δ i → Real Δ y →
    Local.Num Δ (fun w => atCut (i w) (y w))

structure Page (G : Ground M) where
  axis : Axis M
  paid : Paid axis
  entry : M.R → Prop
  low : Unary (M:=M) entry
  cursor : Cursor G
  marks : M.F

namespace Page
variable (p : Page G) (a : Start f facts)

def XAt (s x : M.R) := p.entry x ∧ ∀ t, p.axis.has t → p.axis.lt t s → G.edge p.marks t x

omit [LinearOrder M.N] [Zero M.N] in
theorem xLow {s x : X → M.R} (u : Real Γ s) (v : Real Γ x) :
    Simple Γ (fun z => p.XAt (s z) (x z)) := by
  refine (v.unary p.low).and (allR ?_)
  exact fun _ r _ t => (p.paid.low.has t).imp (((real t).binary (u.comp r) p.paid.low.lt).imp
    ((real t).edge G (v.comp r) (Term.const _)))

def cmp (s x y : M.R) := G.edge a.cmp (Table.key (G:=G) x (p.cursor.atCut s x))
  (Table.key (G:=G) y (p.cursor.atCut s y))

theorem cmpLow {s x y : X → M.R} (u : Real Γ s) (v : Real Γ x) (w : Real Γ y) :
    Simple Γ (fun z => p.cmp a (s z) (x z) (y z)) :=
  (v.pair G ((p.cursor.low u v).numeral G)).edge G (w.pair G ((p.cursor.low u w).numeral G)) (Term.const _)

def row (s b : M.R) : Axis M := ⟨fun x => p.XAt s x ∧ Tag f x (p.cursor.atCut s x) b,p.cmp a s⟩

def Family (s q : M.R) := ∀ i, ∃ y, G.col y G.zero = Register.mom G q i ∧ G.edge p.marks s y

def First (s b : M.R) := ∀ d, (names a.W).has d → (names a.W).lt d b → ¬Bad G (p.row a s d)

def Keep (s b : M.R) := ∃ q tok, b = stamp G (G.pair q tok) ∧ G.edge (tokens a.W a.F) q tok ∧ p.Family s q

structure Sound : Prop where
  source : ∀ x, p.entry x → M.upper x (domain a.W a.F f)
  prev : ∀ s, p.axis.has s → ∀ x, G.edge p.marks s x → p.XAt s x ∧ ∃ b, Tag f x (p.cursor.atCut s x) b
  picks : ∀ s, p.axis.has s → ∀ b, (names a.W).has b → ∀ v, Chosen G a.P (p.row a s b) v →
    (p.First a s b ∨ p.Keep a s b) → ∀ i, G.edge p.marks s (G.col v i)

/-- Directly interpret the original selection at R₁. -/
def start : Page G where
  axis := point G
  paid := pointPaid G
  entry := BeforeCut a.W a.F f a.H (last G)
  low := fun x => beforeLow a.W a.F f a.w (Term.const _) (Real.const _) (real x)
  cursor := ⟨fun _ => pos f (last G),fun _ => posLow f (Real.const _)⟩
  marks := graph G (E:=fun _ => G.edge (selected a.W a.H) (last G))
    (fun _ x => G.edge_def (Term.const _) (Term.const _) x)

theorem startAt (s x : M.R) : G.edge (start a).marks s x ↔ G.edge (selected a.W a.H) (last G) x :=
  graphAt G (E:=fun _ => G.edge (selected a.W a.H) (last G))
    (fun _ y => G.edge_def (Term.const _) (Term.const _) y) s x

theorem startX (s x : M.R) : (start a).XAt s x ↔ BeforeCut a.W a.F f a.H (last G) x :=
  ⟨And.left,fun h => ⟨h,fun _ _ l => (l.1 rfl).elim⟩⟩

theorem startRow (s b : M.R) : (start a).row a s b = Row a.W a.F f a.cmp a.H (last G) b :=
  axisEq (fun x => and_congr (startX a s x) Iff.rfl) (fun _ _ => Iff.rfl)

theorem startSound : (start a).Sound a := by
  refine ⟨fun _ h => h.1,?_,?_⟩
  · intro s _ x t
    have h := (startAt a s x).mp t
    exact ⟨(startX a s x).mpr (selectedBefore a.chart (endHere G) h),
      chosenTag a.chart (endHere G) ((selectedAt a.W a.H _ _).mp h)⟩
  intro s _ b v u r ok i
  rw [startRow] at r
  refine (startAt a s _).mpr ((selectedAt a.W a.H _ _).mpr ⟨_,v,
    (R5TRBooks.read a.chart (endHere G) v _).mpr ⟨?_,u,r,i,rfl⟩⟩)
  rcases ok with h|⟨q,t,rfl,k,fam⟩
  · exact .inr (fun d m l => by have e := h d m l; rw [startRow] at e; exact e)
  refine .inl (keepNow a.w a.writes a.chart k (endHere G) ?_)
  intro j
  obtain ⟨x,y,z⟩ := fam j
  exact ⟨_,y,(selectedAt a.W a.H _ _).mp ((startAt a _ _).mp z)⟩
end Page

/-- The closure cell of b in the original product schedule. -/
def site (G : Ground M) (b : M.R) := right G (left G (G.pair b (right G (last G))))

def idx (G : Ground M) (s b : M.R) := G.pair s (site G b)

omit [LinearOrder M.N] [Zero M.N] in
theorem siteLow {b : X → M.R} (v : Real Γ b) : Real Γ (fun w => site G (b w)) :=
  (Real.const _).pair G ((Real.const _).pair G (v.pair G (Real.const _)))

omit [LinearOrder M.N] [Zero M.N] in
theorem siteMem {A : Axis M} (v : A.has b) : (R5TRClock.cells G A).has (site G b) :=
  rhs _ (lhs _ ⟨_,_,rfl,v,.inr ⟨_,.inr ⟨_,rfl,rfl⟩,rfl⟩⟩)

omit [LinearOrder M.N] [Zero M.N] in
theorem siteLt {A : Axis M} {d : M.R} (v : A.has b) (u : A.has d) (l : A.lt b d) :
    (R5TRClock.cells G A).lt (site G b) (site G d) := by
  have mem : (block G).has (right G (last G)) := .inr ⟨_,.inr ⟨_,rfl,rfl⟩,rfl⟩
  exact high _ (lhs _ ⟨_,_,rfl,v,mem⟩) (lhs _ ⟨_,_,rfl,u,mem⟩)
    (low _ ⟨_,_,rfl,v,mem⟩ ⟨_,_,_,_,rfl,rfl,.inl l⟩)

structure Slice (G : Ground M) where
  A : Axis M
  paid : Paid A
  prev : M.F
  endPt : M.R
  cursor : Cursor G

namespace Slice
variable (a : Start f facts) (d : Slice G)

def mark (K : M.F) (s x : M.R) := ∃ b, (names a.W).has b ∧ G.edge K (idx G s b) x

theorem markLow {K : X → M.F} {s x : X → M.R} (h : Term Γ.fam K) (t : Real Γ s) (u : Real Γ x) :
    Simple Γ (fun z => mark a (K z) (s z) (x z)) :=
  exR fun _ r _ b => ((namesPaid a.W).low.has b).and
    (((t.comp r).pair G (siteLow (real b))).edge G (u.comp r) (r.fam h))

def marks (K : M.F) := graph G (E:=mark a K) (fun t x => markLow a (Term.const _) (real t) (real x))

theorem marksAt (K : M.F) (s x : M.R) : G.edge (marks a K) s x ↔ mark a K s x :=
  graphAt G (E:=mark a K) (fun t y => markLow a (Term.const _) (real t) (real y)) _ _

def page (K : M.F) : Page G := ⟨d.A,d.paid,G.edge d.prev d.endPt,
  fun t => G.edge_def (Term.const _) (Term.const _) t,d.cursor,marks a K⟩

def pool (K : M.F) (s b : M.R) : Axis M :=
  ⟨fun x => (G.edge d.prev d.endPt x ∧ ∀ t, d.A.has t → d.A.lt t s → mark a K t x) ∧
    Tag f x (d.cursor.atCut s x) b,(d.page a K).cmp a s⟩

theorem poolEq (K : M.F) (s b : M.R) : d.pool a K s b = (d.page a K).row a s b := by
  refine axisEq ?_ (fun _ _ => Iff.rfl)
  intro x
  simp only [pool,Page.row,Page.XAt,page,marksAt]

def input : Input M where
  pool K z := d.pool a K (G.col z G.zero) (G.col z G.one)
  mem := by
    intro _ _ _ _ _ h z x
    have s := G.col_def (real z) (Local.Num.const G.zero)
    refine ((G.edge_def (Term.const _) (Term.const _) x).and (allR ?_)).and
      (tagLow f (real x) (d.cursor.low s (real x)) (G.col_def (real z) (Local.Num.const _)))
    exact fun _ r _ t => (d.paid.low.has t).imp (((real t).binary (s.comp r) d.paid.low.lt).imp
      (markLow a (r.fam h) (real t) (real (r.real x))))
  cmp := fun _ z x y => (d.page a a.H).cmpLow a (G.col_def (real z) (Local.Num.const _)) (real x) (real y)

def eligibleAt (K : M.F) (s b : M.R) := (∀ c, (names a.W).has c → (names a.W).lt c b →
    ¬Bad G (d.pool a K s c)) ∨ ∃ q tok, b = stamp G (G.pair q tok) ∧ G.edge (tokens a.W a.F) q tok ∧
    ∀ i, ∃ c x, (names a.W).has c ∧ (names a.W).lt c b ∧
      G.col x G.zero = Register.mom G q i ∧ G.edge K (idx G s c) x

theorem inputAt (K : M.F) (s b : M.R) : (d.input a).pool K (G.pair s b) = d.pool a K s b := by
  simp only [input,(R5TRBooks.sides G s b).1,(R5TRBooks.sides G s b).2]

theorem admitLow {K : X → M.F} {s b : X → M.R} (h : Term Γ.fam K) (t : Real Γ s) (u : Real Γ b) :
    Simple Γ (fun z => d.eligibleAt a (K z) (s z) (b z)) := by
  have l := (namesPaid a.W).low
  refine Simple.or (allR ?_) (exR ?_)
  · intro _ _ _ r _ c
    refine (l.has c).imp (((real c).binary (u.comp r) l.lt).imp (Simple.neg (exR ?_)))
    intro _ _ _ k _ v
    simp only [←inputAt a d]
    refine ((t.comp (r.trans k)).pair G (real (k.real c))).use
      (P:=fun _ y => Stream G ((d.input a).pool _ y).has ((d.input a).pool _ y).lt _) ?_
    exact fun _ j _ w => (d.input a).stream G ((r.trans (k.trans j)).fam h) w (j.real v)
  intro _ _ _ r _ v
  refine exR ?_
  intro _ _ _ k _ e
  have p := r.trans k
  have q := real (k.real v)
  refine ((u.comp p).eq ((Real.const _).pair G (q.pair G (real e)))).and
    ((G.edge_def (Term.const _) (k.real v) e).and (allN ?_))
  intro _ _ _ j _ i
  refine exR ?_
  intro _ _ _ m _ c
  refine exR ?_
  intro _ _ _ n _ x
  have z := m.trans n
  have g := j.trans z
  have y := p.trans g
  have b' := real (n.real c)
  exact (l.has (n.real c)).and ((b'.binary (u.comp y) l.lt).and
    (((G.col_def (real x) (Local.Num.const _)).eq (Register.momLow (q.comp g) (num (z.num i)))).and
    (((t.comp y).pair G (siteLow b')).edge G (real x) (y.fam h))))

def rule (K : M.F) (z x : M.R) := ∃ s b, z = idx G s b ∧ d.eligibleAt a K s b ∧
  ∃ u, Chosen G a.P (d.pool a K s b) u ∧ ∃ i, G.col u i = x

theorem lower : Lower (M:=M) (d.rule a) := by
  intro _ _ _ _ _ h z x
  refine exR ?_
  intro _ _ _ r _ s
  refine exR ?_
  intro _ _ _ k _ b
  have y := r.trans k
  have t := real (k.real s)
  refine ((real (y.real z)).eq (t.pair G (siteLow (real b)))).and
    ((d.admitLow a (y.fam h) t (real b)).and (exR ?_))
  intro _ _ _ m _ u
  refine Simple.and ?_ (exN ?_)
  · simp only [←inputAt a d]
    refine ((t.pair G (real b)).comp m).use (P:=fun _ j => Chosen G a.P ((d.input a).pool _ j) _) ?_
    exact fun _ l _ i => (d.input a).chosenLow G a.P a.price.paid.low ((y.trans (m.trans l)).fam h) i (l.real u)
  exact fun _ n _ i => (G.col_def (real (n.real u)) (num i)).eq (real ((y.trans (m.trans n)).real x))

def schedule := product G d.A (R5TRClock.cells G (names a.W))
variable {K V : M.F} {a d}

theorem earlier (e : Earlier G (d.schedule a) K (idx G s b) V)
    (hb : (names a.W).has b) {t c : M.R} (ht : d.A.has t) (hc : (names a.W).has c)
    (l : d.A.lt t s ∨ t = s ∧ (names a.W).lt c b) (x : M.R) :
    G.edge V (idx G t c) x ↔ G.edge K (idx G t c) x := by
  rw [e.read]
  refine and_iff_left ⟨⟨_,_,rfl,ht,siteMem hc⟩,_,_,_,_,rfl,rfl,?_⟩
  exact l.imp_right (fun h => ⟨h.1,siteLt hc hb h.2⟩)

theorem read (h : Chart G (d.schedule a) (d.rule a) K) (hs : d.A.has s)
    (hb : (names a.W).has b) (x : M.R) : G.edge K (idx G s b) x ↔ d.eligibleAt a K s b ∧
      ∃ u, Chosen G a.P (d.pool a K s b) u ∧ ∃ i, G.col u i = x := by
  obtain ⟨V,e,v⟩ := h (idx G s b) ⟨_,_,rfl,hs,siteMem hb⟩
  have same (z) : d.pool a V s z = d.pool a K s z := by
    refine axisEq ?_ (fun _ _ => Iff.rfl)
    intro y
    exact and_congr (and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun t =>
      forall_congr' fun l => exists_congr fun _ => and_congr_right fun g => earlier e hb t g (.inl l) y) Iff.rfl
  have adm : d.eligibleAt a V s b ↔ d.eligibleAt a K s b := by
    simp only [eligibleAt,same]
    exact or_congr_right (exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => forall_congr' fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr_right fun t => and_congr_right fun l => and_congr_right fun _ =>
      earlier e hb hs t (.inr ⟨rfl,l⟩) _)
  rw [v,←adm,←same]
  refine ⟨?_,fun u => ⟨_,_,rfl,u⟩⟩
  rintro ⟨t,c,g,r⟩
  obtain ⟨rfl,k⟩ := G.pair_eq g
  obtain rfl := (G.pair_eq (G.pair_eq (G.pair_eq k).2).2).1
  exact r

theorem sound (h : Chart G (d.schedule a) (d.rule a) K)
    (src : ∀ x, G.edge d.prev d.endPt x → M.upper x (domain a.W a.F f)) : (d.page a K).Sound a := by
  refine ⟨src,?_,?_⟩
  · intro t ht x v
    obtain ⟨b,g,z⟩ := (marksAt _ _ _ _).mp v
    obtain ⟨_,u,w,i,rfl⟩ := (read h ht g _).mp z
    rw [poolEq] at w
    exact ⟨(w.1.1 i).1,_,(w.1.1 i).2⟩
  intro t ht b hb u c l i
  refine (marksAt a K t _).mpr ⟨_,hb,(read h ht hb _).mpr ⟨?_,u,by rwa [poolEq],i,rfl⟩⟩
  rcases l with l|⟨q,tok,rfl,v,p⟩
  · exact .inl (fun b o m => by rw [poolEq]; exact l _ o m)
  refine .inr ⟨q,tok,rfl,v,?_⟩
  intro j
  obtain ⟨x,eq,mx⟩ := p j
  obtain ⟨y,gy,r⟩ := (marksAt _ _ _ _).mp mx
  obtain ⟨_,w,k,n,rfl⟩ := (read h ht gy _).mp r
  obtain ⟨β,⟨b',z⟩,prev⟩ := ((tokenAt _ _ _ _).mp v).1 j
  rw [←show _ = Rows.mother G (G.col q j) from eq] at z
  exact ⟨y,_,gy,earlierName a.writes b' z prev (k.1.1 n).2,eq,r⟩
end Slice
end
end R5TRAssembly
