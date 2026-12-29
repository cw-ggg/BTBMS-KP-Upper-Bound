import R5NewLogicPower
import R5NewLogicCore
import R5NewStationBase

/-! 只需起点、规则请求终点这两组公式在关系结构中可定义。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5NewLogic
open GapStudy GapStudy.Refutation GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO.ACA R5NewStation

variable {U : Type} {R : Relations U} {x : U} {D : Table}

structure Coding (R : Relations U) (x : U) (D : Table) where
  world : U → D.S.W
  tag : U → Prop
  onto (v) : ∃ z, tag z ∧ world z = v
  starts (i) : Definable R x (fun z => tag z ∧ D.P i (world z) ∧ ∃ n, D.m n (D.E (world z)))
  targets (w : D.S.W) (r : D.Need w) (i) : Definable R x
    (fun z => tag z ∧ D.P i (world z) ∧ ∃ f : D.S.Hom w (world z), D.holds f r)

variable (c : Coding R x D) (s : Saturated R x) (h : D.Rules)
include c s h

theorem Coding.realize (A : D.S.W → Prop)
    (a : ∀ i, Definable R x (fun z => c.tag z ∧ D.P i (c.world z) ∧ A (c.world z)))
    (b : ∀ i, ∃ v, D.P i v ∧ A v) : ∃ v : D.high.W, A v.val := by
  have u (i) : ∃ z, ∀ j ≤ i, c.tag z ∧ D.P j (c.world z) ∧ A (c.world z) := by
    obtain ⟨v,p,f⟩ := b i
    obtain ⟨z,t,rfl⟩ := c.onto v
    exact ⟨z,fun _ l => ⟨t,h.drop l p,f⟩⟩
  obtain ⟨z,l⟩ := s _ a u
  exact ⟨⟨c.world z,fun i => (l i).2.1⟩,(l 0).2.2⟩

theorem Coding.rich : D.Rich := by
  intro w r b
  apply c.realize s h (fun v => ∃ f : D.S.Hom w.val v, D.holds f r) (c.targets w.val r)
  intro i
  obtain ⟨v,f,p,a⟩ := b i
  exact ⟨v,p,f,a⟩

theorem Coding.start (a : ∀ i, D.start i) : ∃ w : D.high.W, ∃ n, D.m n (D.E w.val) :=
  c.realize s h _ c.starts a

omit c s h

variable (rich : D.Rich) {w : D.high.W}

theorem lower_of (h : D.Rules) {X : D.R.D w.val} {n} (a : D.m n X) :
    (D.view h).lower.app (w:=w) n X := fun v _ => ⟨v,D.high.unit v,h.keepM _ a⟩

include rich h

omit h in
theorem threshold (X : D.R.D w.val)
    (a : ∀ ⦃v⦄ (f : D.high.Hom w v), D.Step (D.R.map f X)) :
    ∃ b, ∀ ⦃v⦄ (f : D.S.Hom w.val v), D.P b v → D.Step (D.R.map f X) := by
  by_contra e
  have u (b) : ∃ v, ∃ f : D.S.Hom w.val v, D.P b v ∧ ¬D.Step (D.R.map f X) := by
    by_contra l
    apply e
    exact ⟨b,fun v f p => by_contra fun t => l ⟨v,f,p,t⟩⟩
  obtain ⟨v,f,k⟩ := rich (w:=w) (.failure X) u
  exact k (a f)

structure Numerals (D : Table) : Prop where
  zero : D.rel Raw.zeroIndex D.zero D.zero
  succ (i) : D.rel Raw.succIndex i (D.succ i)

theorem induction (num : Numerals D) : (D.view h).Induction := by
  intro w X z t n v f
  obtain ⟨u,g,p⟩ := z f D.zero num.zero (D.high.unit v)
  let j := D.high.comp f g
  let Y := D.R.map j X
  have e : D.m D.zero Y := by simpa only [Y,j,Fibre.two,Fibre.one] using! p
  have ok : ∀ ⦃r⦄ (k : D.high.Hom u r), D.Step (D.R.map k Y) := by
    intro r k i l
    have a : D.m i (D.R.map (D.high.comp j k) X) := by rw [D.R.two]; exact l
    have q := t (D.high.comp j k) i (D.succ i) (num.succ i) (lower_of (w:=r) h a)
    obtain ⟨s,m,o⟩ := q (D.high.unit r)
    refine ⟨s.val,m,?_⟩
    change D.m (D.succ i) (D.R.map (D.high.comp (D.high.unit r) m)
      (D.R.map (D.high.comp j k) X)) at o
    simpa only [Fibre.two,Fibre.one] using! o
  obtain ⟨b,l⟩ := threshold (w:=u) rich Y ok
  have a (i) : ∃ r, ∃ k : D.S.Hom u.val r, D.P i r ∧ D.m n (D.R.map k Y) := by
    obtain ⟨r,k,d,m⟩ := h.through (max b i) Y (u.property _) e
      (fun _ k a => l k (h.drop (le_max_left ..) a)) n
    exact ⟨r,k,h.drop (le_max_right ..) d,m⟩
  obtain ⟨r,k,d⟩ := rich (w:=u) (.through Y n) a
  refine ⟨r,D.high.comp g k,?_⟩
  change D.m n (D.R.map (D.high.comp f (D.high.comp g k)) X)
  change D.m n (D.R.map k (D.R.map (D.high.comp f g) X)) at d
  simpa only [Fibre.two] using d

theorem falls {n} (a : (D.view h).lower.app (w:=w) n (D.E w.val)) :
    ∃ v, ∃ _ : D.high.Hom w v, ∃ j, D.m j (D.E v.val) ∧ D.χ j n := by
  obtain ⟨u,g,p⟩ := a (D.high.unit w)
  have b : D.m n (D.E u.val) := by
    change D.m n (D.R.map (D.high.comp (D.high.unit w) g) (D.E w.val)) at p
    rwa [h.pass] at p
  have step (i) : ∃ r, ∃ k : D.S.Hom u.val r, D.P i r ∧ D.holds k (.back n) := by
    obtain ⟨r,⟨k⟩,l,q⟩ := h.back i u.val n (u.property _) b
    exact ⟨r,k,l,q⟩
  obtain ⟨r,k,t⟩ := rich (w:=u) (.back n) step
  exact ⟨r,D.high.comp g k,t⟩

omit rich

omit h in
theorem arithmetic_eq : arithmetic = R5NewStation.arith := by
  funext i
  match i with
  | 0 | 1 | _+2 => rfl

structure Reads (D : Table) (p : Low) : Prop extends Numerals D where
  arith (i) (a : ℕ → D.N) : D.eval a (R5NewStation.arith i)
  comp (a : ℕ → D.N) : D.χ (a 0) (a 1) → D.eval a p

def descending (p : Low) : Low :=
  .all .num (.imp (.mem 0 0) (.neg (.all .num (.imp (.mem 0 0) (.neg p)))))

def prevents (p : Low) : Low := .imp (descending p) Refutation.empty

omit h in
theorem reflect_of_min {p : Low} (χ : (M : Model) → M.N → M.N → Prop)
    (e : ∀ M : Model, Numeric M → LevelCA M 1 → ∀ a : Env M, p.eval a → χ M (a.n 0) (a.n 1))
    (l : ∀ M : Model, Numeric M → LevelCA M 1 → ∀ X : M.R, (∃ x, M.lower x X) →
      ∃ x, M.lower x X ∧ ∀ y, χ M y x → ¬M.lower y X) : Reflected (prevents p) := by
  intro M n c a
  rw [prevents,Low.imp_eval]
  intro d x m
  obtain ⟨y,t,f⟩ := l M n c _ ⟨x,m⟩
  apply (Low.imp_eval _ _ _).mp (d y) t
  intro z
  exact (Low.imp_eval _ _ _).mpr (fun b q => f z (e _ n c _ q) b)

include rich

theorem counter {p : Low} (l : Pure p) (read : Reads D p) (a : (D.view h).Args w)
    (e : a.r 0 = D.E w.val) : (D.view h).low (D.view h).upper a (descending p) := by
  let M := D.view h
  intro v f x
  apply M.low_imp.mpr
  intro u g b z j t
  have k := M.lower.keep j b
  change M.lower.app (w:=z) x (D.R.map j (D.R.map g (D.R.map f (a.r 0)))) at k
  rw [e,h.pass,h.pass,h.pass] at k
  obtain ⟨r,y,n,c,d⟩ := falls (w:=z) h rich k
  have q := t y n
  have u : M.lower.app (w:=r) n
      (D.R.map y (D.R.map j (D.R.map g (D.R.map f (a.r 0))))) := by
    rw [e,h.pass,h.pass,h.pass,h.pass]
    exact lower_of (w:=r) h c
  apply M.low_refute (M.low_mp q u)
  exact (h.pure_iff _ l _).mpr (read.comp _ d)

theorem contradiction {p : Low} (l : Pure p) (read : Reads D p) (e : Reflected (prevents p))
    {n} (m : D.m n (D.E w.val)) : False := by
  let M := D.view h
  have b : ArithmeticOK M := by
    intro i v a
    rw [arithmetic_eq]
    exact (h.pure_iff _ (numerical i).1 a).mpr (read.arith i a.n)
  have j := force M e b (induction h rich read.toNumerals) (h.adequate rich)
  obtain ⟨z⟩ := M.fam w
  let a : M.Args w := ⟨fun _ => n,fun _ => D.E w.val,fun _ => z⟩
  have k : M.low M.upper a (prevents p) := (M.statement_iff _).mp j a
  have t := M.low_mp k (counter h rich l read a rfl)
  have g := t (D.high.unit w) n
  rw [Worlds.move_unit] at g
  exact M.low_refute g (lower_of (w:=w) h m)

omit h

variable {q : Primitive.Presented} (b : D.Base q)

theorem bad {n} (m : D.m n (D.E w.val)) : (D.view b.toRules).Bad (w:=w) q (D.E w.val) := by
  refine ⟨⟨n,lower_of (w:=w) b.toRules m⟩,?_,?_⟩
  · intro v f i a
    obtain ⟨u,g,p⟩ := a (D.high.unit v)
    change D.m i (D.R.map (D.high.comp (D.high.unit v) g) (D.R.map f (D.E w.val))) at p
    rw [b.pass,b.pass] at p
    exact b.domain p
  intro v f i a
  change (D.view b.toRules).lower.app (w:=v) i (D.R.map f (D.E w.val)) at a
  rw [b.pass] at a
  obtain ⟨u,g,j,t,k⟩ := falls (w:=v) b.toRules rich a
  refine ⟨u,g,j,?_,b.relation k⟩
  change (D.view b.toRules).lower.app (w:=u) j (D.R.map g (D.R.map f (D.E w.val)))
  rw [b.pass,b.pass]
  exact lower_of (w:=u) b.toRules t

omit rich
include c s

theorem from_min {p : Low} (h : D.Rules) (l : Pure p) (read : Reads D p)
    (e : Reflected (prevents p)) (a : ∀ i, D.start i) : False := by
  obtain ⟨w,n,m⟩ := c.start s h a
  exact contradiction (w:=w) h (c.rich s h) l read e m

def Minima (q : Primitive.Presented) := ∀ A : Model, Numeric A → LevelCA A 1 → HasMin A q.declared

include b in
theorem from_program (e : Minima q) (a : ∀ i, D.start i) : False := by
  obtain ⟨w,n,m⟩ := c.start s b.toRules a
  have r := c.rich s b.toRules
  have t : ArithmeticOK (D.view b.toRules) := by
    intro i v y
    rw [arithmetic_eq]
    exact b.arithmetic i y
  exact exclude _ e t (induction b.toRules r ⟨b.zero,b.succ⟩) (b.toRules.adequate r)
    (bad (w:=w) r b m)
end R5NewLogic
