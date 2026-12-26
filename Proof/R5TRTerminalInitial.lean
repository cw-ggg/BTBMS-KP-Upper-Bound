import R5TRTerminalPairs

/-! Initial fibres whose least bad sign may drop. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TRTerminal
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment
open R5WCode Encodable Denumerable
open TBMS.Native (Entry Column)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section

open Words
variable {M : Model} {G : Ground M}

theorem wf_of_good (w : HasW G) {A : Axis M} (d : A.Defined) (h : ¬ Bad G A) :
    InternalWF M A.has A.lt := by
  obtain ⟨B,rfl,k⟩ := full w
  exact (B.criterion d.has d.lt (fun _ _ => k _)).mp fun q s => h ⟨q,s⟩

/-- All records remain unchanged. A copy indexed by β admits all actual
labels at most β. A descent uses the same upper bound in every column. -/
structure Initial (G : Ground M) where
  cuts : Axis M
  signs : Axis M
  tie : Axis M
  X : Pools G
  names : M.F
  clock : Paid cuts
  order : Paid signs
  fixed : Paid tie
  support : Fusion.Support tie cuts X

namespace Initial
variable (D : Initial G)

def mark (s x b : M.R) := G.edge D.names (G.pair s x) b

def below (s b x : M.R) := (D.X.row s).has x ∧ ∃ a, D.mark s x a ∧ (a=b ∨ D.signs.lt a b)

def fullRow (s b : M.R) : Axis M :=
  ⟨fun x => (D.X.row s).has x ∧ D.mark s x b,(D.X.row s).lt⟩

def boundRow (s b : M.R) : Axis M := ⟨D.below s b,(D.X.row s).lt⟩

structure Priority : Prop where
  domain : ∀ s, D.cuts.has s → ∀ x, (D.X.row s).has x → ∀ b, D.mark s x b → D.signs.has b
  next : ∀ s, D.cuts.has s → ∀ x y b, (D.X.row s).has x → (D.X.row s).has y →
    (D.X.row s).lt y x → D.mark s x b → ∃ a, D.mark s y a ∧ (a=b ∨ D.signs.lt a b)

def Incl (s z : M.R) := ∃ b x, z = G.pair b x ∧ D.signs.has b ∧ D.below s b x

def Rel (s z : M.R) := ∃ b x y, z = G.pair (G.pair b y) (G.pair b x) ∧ (D.X.row s).lt y x

variable {X : Type} {Γ : Ctx M X} {s b x : X → M.R}

theorem belowLow (u : Real Γ s) (v : Real Γ b) (t : Real Γ x) :
    Simple Γ (fun w => D.below (s w) (b w) (x w)) := by
  refine (u.edge G t (Term.const _)).and (exR ?_)
  intro _ _ _ r _ h
  exact (((u.comp r).pair G (t.comp r)).edge G (real h) (Term.const _)).and
    (((real h).eq (v.comp r)).or ((real h).binary (v.comp r) D.order.low.lt))

theorem inclLow : Binary (M:=M) D.Incl := by
  intro _ _ _ _ a t
  refine exR ?_
  intro _ _ _ r _ u
  refine exR ?_
  intro _ _ _ l _ v
  have m := r.trans l
  exact ((real (m.real t)).eq ((real (l.real u)).pair G (real v))).and
    ((D.order.low.has (l.real u)).and (D.belowLow (real (m.real a)) (real (l.real u)) (real v)))

theorem relLow : Binary (M:=M) D.Rel := by
  intro _ _ _ _ a t
  refine exR ?_
  intro _ _ _ r _ u
  refine exR ?_
  intro _ _ _ l _ v
  refine exR ?_
  intro _ _ _ k _ w
  have m := r.trans (l.trans k)
  have B := real ((l.trans k).real u)
  have V := real (k.real v)
  exact ((real (m.real t)).eq ((B.pair G (real w)).pair G (B.pair G V))).and
    ((real (m.real a)).edge G ((real w).pair G V) (Term.const _))

def P : Pools G := ⟨(binary_family G D.inclLow).choose,(binary_family G D.relLow).choose⟩
def A := product G D.signs D.tie

theorem inc (s z : M.R) : (D.P.row s).has z ↔ D.Incl s z :=
  (binary_family G D.inclLow).choose_spec _ _

theorem rel (s y x : M.R) : (D.P.row s).lt y x ↔ D.Rel s (G.pair y x) :=
  (binary_family G D.relLow).choose_spec _ _

theorem supp : Fusion.Support D.A D.cuts D.P := by
  intro s h z e
  obtain ⟨b,x,rfl,t,v⟩ := (D.inc _ _).mp e
  exact ⟨_,_,rfl,t,D.support _ h x v.1⟩

theorem wrap {s b q : M.R} (a : D.signs.has b)
    (d : Stream G (D.below s b) (D.X.row s).lt q) :
    ∃ u, Stream G (D.P.row s).has (D.P.row s).lt u ∧
      ∀ i, G.col u i = G.pair b (G.col q i) := by
  obtain ⟨u,t⟩ := G.of_bits (P:=fun i j => M.lower j (G.pair b (G.col q i)))
    (fun i j => (num j).mem ((Real.const _).pair G (G.col_def (Real.const _) (num i))))
  have e (i) : G.col u i = G.pair b (G.col q i) := M.real_ext (t i)
  refine ⟨u,⟨?_,?_⟩,e⟩
  · intro i
    rw [D.inc,e]
    exact ⟨_,_,rfl,a,d.1 i⟩
  intro i
  rw [D.rel,e,e]
  exact ⟨_,_,_,rfl,d.2 i⟩

theorem split {s u : M.R} (d : Stream G (D.P.row s).has (D.P.row s).lt u) :
    ∃ b q, D.signs.has b ∧ Stream G (D.below s b) (D.X.row s).lt q ∧
      ∀ i, G.col u i = G.pair b (G.col q i) := by
  obtain ⟨b,x,z,a,_⟩ := (D.inc _ _).mp (d.1 G.zero)
  obtain ⟨q,t⟩ := G.of_bits (P:=fun i j => M.lower j (G.col (G.col u i) G.one))
    (fun i j => (num j).mem (G.col_def (G.col_def (Real.const _) (num i)) (Local.Num.const _)))
  have rhs (i y) (h : G.col u i = G.pair b y) : G.col q i = y :=
    M.real_ext fun j => (t i j).trans (by rw [h,G.col_mem]; exact G.right _ _ _)
  have eq : ∀ i, G.col u i = G.pair b (G.col q i) := by
    apply G.induction (P:=fun i => G.col u i = G.pair b (G.col q i))
      ((G.col_def (Real.const _) (num (numId M))).eq ((Real.const _).pair G
        (G.col_def (Real.const _) (num (numId M)))))
    · rw [rhs _ _ z,z]
    intro i ih
    obtain ⟨c,_,y,h,_⟩ := (D.rel _ _ _).mp (d.2 i)
    obtain ⟨p,r⟩ := G.pair_eq h
    obtain rfl := (G.pair_eq (ih.symm.trans r)).1
    rw [rhs _ _ p,p]
  refine ⟨b,q,a,⟨?_,?_⟩,eq⟩
  · intro i
    obtain ⟨c,y,h,_,k⟩ := (D.inc _ _).mp (d.1 i)
    obtain ⟨rfl,rfl⟩ := G.pair_eq ((eq i).symm.trans h)
    exact k
  intro i
  obtain ⟨c,v,y,h,r⟩ := (D.rel _ _ _).mp (d.2 i)
  rw [eq,eq] at h
  obtain ⟨p,t'⟩ := G.pair_eq h
  obtain ⟨_,rfl⟩ := G.pair_eq p
  obtain ⟨_,rfl⟩ := G.pair_eq t'
  exact r

/-- A single smaller actual label would give a new stream at a strictly smaller
bound. Take the internal set of terms of the original stream below that bound. -/
theorem shrink (w : HasW G) (p : D.Priority) {s b q : M.R} (hs : D.cuts.has s)
    (d : Stream G (D.below s b) (D.X.row s).lt q) (i : M.N) {a : M.R}
    (h : D.mark s (G.col q i) a) : Bad G (D.boundRow s a) := by
  by_contra bad
  have low : (D.boundRow s a).Defined :=
    ⟨fun t => D.belowLow (Real.const _) (Real.const _) (real t),
      (D.X.input.defined D.names s).lt⟩
  obtain ⟨F,r⟩ := unary_family G.low (P:=fun x => ∃ j, G.col q j = x)
    (fun t => exN fun _ k _ u => (G.col_def (Real.const q) (num u)).eq (real (k.real t)))
  obtain ⟨x,⟨v,c,g,e⟩,k,l⟩ := wf_of_good w low bad F
    ⟨_,⟨(d.1 i).1,_,h,.inl rfl⟩,(r _).mpr ⟨i,rfl⟩⟩
  obtain ⟨j,rfl⟩ := (r _).mp k
  have u := (d.1 (G.succ j)).1
  obtain ⟨t,o,f⟩ := p.next _ hs _ _ _ v u (d.2 j) g
  apply l _ ⟨u,t,o,?_⟩ (d.2 j) ((r _).mpr ⟨_,rfl⟩)
  rcases f with rfl|f
  · exact e
  rcases e with rfl|e
  · exact .inr f
  exact .inr (D.order.order.trans _ _ _ (p.domain _ hs _ u _ o) (p.domain _ hs _ v _ g)
    (p.domain _ hs _ (d.1 i).1 _ h) f e)

def Least (s b q : M.R) := D.signs.has b ∧ Chosen G D.tie (D.fullRow s b) q ∧
  ∀ a, D.signs.has a → D.signs.lt a b → ¬Bad G (D.fullRow s a)

theorem unwrap (w : HasW G) (p : D.Priority) {s u : M.R} (hs : D.cuts.has s)
    (pick : Fusion.pick D.A D.P s u) :
    ∃ b q, D.Least s b q ∧ ∀ i, G.col u i = G.pair b (G.col q i) := by
  obtain ⟨b,q,a,d,e⟩ := D.split pick.1
  have minimal (c : M.R) (t : D.signs.has c) (l : D.signs.lt c b) : ¬Bad G (D.boundRow s c) := by
    rintro ⟨v,r⟩
    obtain ⟨z,k,h⟩ := D.wrap t r
    apply pick.2 z k G.zero
    refine ⟨fun i g => (G.ar.zero _ g).elim,?_⟩
    rw [h,e]
    exact ⟨_,_,_,_,rfl,rfl,.inl l⟩
  have any {c v} (r : Stream G (D.fullRow s c).has (D.fullRow s c).lt v) :
      Stream G (D.below s c) (D.X.row s).lt v :=
    ⟨fun j => ⟨(r.1 j).1,_,(r.1 j).2,.inl rfl⟩,r.2⟩
  refine ⟨b,q,⟨a,⟨⟨?_,d.2⟩,?_⟩,?_⟩,e⟩
  · intro i
    obtain ⟨v,c,h,rfl|l⟩ := d.1 i
    · exact ⟨v,h⟩
    exact (minimal c (p.domain _ hs _ v _ h) l (D.shrink w p hs d i h)).elim
  · rintro v r i ⟨t,l⟩
    obtain ⟨z,k,h⟩ := D.wrap a (any r)
    apply pick.2 z k i
    refine ⟨fun j m => by rw [h,e,t j m],?_⟩
    rw [h,e]
    exact ⟨_,_,_,_,rfl,rfl,.inr ⟨rfl,l⟩⟩
  rintro c t l ⟨v,r⟩
  exact minimal _ t l ⟨v,any r⟩

/-- At a successor the old pair persists and its actual label can decrease.
At a limit this is needed only for a pair occurring on a final segment. -/
def Preserve := ∀ s, D.cuts.has s → ∀ i b x y,
  (∃ j, D.cuts.has j ∧ D.cuts.lt j s ∧ ∀ k, D.cuts.has k → (j=k ∨ D.cuts.lt j k) →
    D.cuts.lt k s → ∃ q, D.Least k b q ∧ G.col q i = x ∧ G.col q (G.succ i) = y) →
  D.below s b x ∧ (D.X.row s).lt y x

/-- Supply actual choices in the premise of the physical two-term test.
A universal implication over an empty set of earlier choices would be insufficient. -/
theorem carry (w : HasW G) (p : D.Priority) (pres : D.Preserve)
    (start : ∀ s, D.cuts.has s → (¬∃ j, D.cuts.has j ∧ D.cuts.lt j s) →
      ∃ b, D.signs.has b ∧ Bad G (D.fullRow s b)) :
    ∀ s, D.cuts.has s → Fusion.nonincrease D.A D.cuts D.P s := by
  have a : Paid D.A := productPaid G _ _ w D.order D.fixed
  have base (s) (hs : D.cuts.has s) (ne : ¬∃ j, D.cuts.has j ∧ D.cuts.lt j s) : D.P.bad s := by
    obtain ⟨b,t,u,r⟩ := start _ hs ne
    obtain ⟨v,h,_⟩ := D.wrap (s:=s) (q:=u) t
      ⟨fun i => ⟨(r.1 i).1,_,(r.1 i).2,.inl rfl⟩,r.2⟩
    exact ⟨v,h⟩
  have test : actualPairs D.A D.cuts D.P := by
    rintro s hs i _ _ ⟨j,h,l,e⟩
    obtain ⟨u,t,rfl,rfl⟩ := e j h (.inl rfl) l
    obtain ⟨b,q,g,eq⟩ := D.unwrap w p h t
    have keep : D.below s b (G.col q i) ∧ (D.X.row s).lt (G.col q (G.succ i)) (G.col q i) := by
      refine pres s hs i b _ _ ⟨j,h,l,?_⟩
      intro k hk jk ks
      obtain ⟨v,vp,x,y⟩ := e k hk jk ks
      obtain ⟨c,r,cr,rv⟩ := D.unwrap w p hk vp
      rw [eq,rv] at x y
      obtain ⟨rfl,z⟩ := G.pair_eq x
      exact ⟨r,cr,z,(G.pair_eq y).2⟩
    rw [D.inc,D.rel,eq,eq]
    exact ⟨⟨_,_,rfl,g.1,keep.1⟩,⟨_,_,_,rfl,keep.2⟩⟩
  exact Fusion.propagate _ _ _ a D.clock D.supp (pairs a D.clock D.supp test base) base

theorem leastAt (w : HasW G) (p : D.Priority) (pres : D.Preserve)
    (start : ∀ s, D.cuts.has s → (¬∃ j, D.cuts.has j ∧ D.cuts.lt j s) →
      ∃ b, D.signs.has b ∧ Bad G (D.fullRow s b)) {s} (hs : D.cuts.has s) :
    ∃ b q, D.Least s b q := by
  obtain ⟨_,pick,_⟩ := D.carry w p pres start s hs
  obtain ⟨b,q,e,_⟩ := D.unwrap w p hs pick
  exact ⟨b,q,e⟩

end Initial
end
end R5TRTerminal
