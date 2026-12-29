import R5NewStationTable

/-! §7 的高位模型。饱和性只需实现列出的有限公式族，不能假定任意
外部谓词若有任意大站数的终点就有高位终点。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5NewStation.Table
open GapStudy.Refutation GapStudy.ThreeSort
variable (D : R5NewStation.Table)

abbrev high : Site where
  W := {w // ∀ b, D.P b w}
  Hom w v := D.S.Hom w.val v.val
  unit w := D.S.unit w.val
  comp := D.S.comp

abbrev restrict (X : Fibre D.S) : Fibre D.high where
  D w := X.D w.val
  map f := X.map f
  one := X.one
  two := X.two

abbrev numbers : Fibre D.high where
  D _ := D.N
  map _ := id
  one _ := rfl
  two _ _ _ := rfl

abbrev numeric (p : D.N → D.N → Prop) : Binary D.numbers D.numbers where
  app := p
  keep _ := id
  reg {w} _ _ h := by obtain ⟨_,_,e⟩ := h (D.high.unit w); exact e

abbrev dense {S : Site} (X Y : Fibre S) (p : ∀ {w}, X.D w → Y.D w → Prop) : Binary X Y where
  app := fun {w} x y => ∀ ⦃v⦄ (f : S.Hom w v), ∃ u, ∃ g : S.Hom v u,
    p (X.map (S.comp f g) x) (Y.map (S.comp f g) y)
  keep := by
    intro w v f x y a u g
    obtain ⟨z,k,e⟩ := a (S.comp f g)
    exact ⟨z,k,by simpa only [Fibre.two] using e⟩
  reg := by
    intro w x y a v f
    obtain ⟨z,g,e⟩ := a f
    obtain ⟨u,k,b⟩ := e (S.unit z)
    exact ⟨u,S.comp g k,by simpa only [Fibre.one,Fibre.two] using b⟩

abbrev view (h : D.Rules) : Worlds D.high where
  N := D.numbers
  R := D.restrict D.R
  F := D.restrict D.F
  num _ := ⟨D.zero⟩
  real w := (h.names w.val).1
  fam w := (h.names w.val).2.1
  eqN := D.numeric Eq
  pred k := D.numeric (D.rel k)
  lower := dense D.numbers (D.restrict D.R) (fun {_} => D.m)
  raw := dense (D.restrict D.R) (D.restrict D.F) (fun {_} => D.u)
  equiv _ := eq_equivalence
  compatible := by intro _ _ _ _ _ _ e t; cases e; cases t; exact Iff.rfl
  agrees := by intro _ _ _ _ e; cases e; exact Iff.rfl

inductive Need (w : D.S.W) where
  | prepare (d : ℕ) (a : D.A.D w)
  | makeN (p : Low) (a : D.A.D w)
  | makeR (k : ℕ) (p : Low) (a : D.A.D w)
  | gate (p : Gate) (t : D.T.D w) (a : D.A.D w)
  | member (p : Low) (x : D.R.D w) (a : D.A.D w)
  | element (k : ℕ) (p : Low) (y : D.F.D w) (a : D.A.D w)
  | failure (x : D.R.D w)
  | through (x : D.R.D w) (n : D.N)
  | back (n : D.N)

def holds {w v : D.S.W} (f : D.S.Hom w v) : D.Need w → Prop
  | .prepare d a => ∃ t, D.O d t (D.A.map f a)
  | .makeN p a => ∃ x, D.useN p x (D.A.map f a)
  | .makeR k p a => ∃ y, D.useR k p y (D.A.map f a)
  | .gate p t a => D.V p (D.T.map f t) (D.A.map f a) ∨ D.challenge p (D.T.map f t) (D.A.map f a)
  | .member p x a => D.m ((D.read (D.A.map f a)).n 0) (D.R.map f x) ∨ D.block 0 p (D.A.map f a)
  | .element k p y a => D.u ((D.read (D.A.map f a)).r 0) (D.F.map f y) ∨ D.block k p (D.A.map f a)
  | .failure x => ¬ D.Step (D.R.map f x)
  | .through x n => D.m n (D.R.map f x)
  | .back n => ∃ j, D.m j (D.E v) ∧ D.χ j n

def Rich := ∀ ⦃w : D.high.W⦄ (r : D.Need w.val),
  (∀ b, ∃ v, ∃ f : D.S.Hom w.val v, D.P b v ∧ D.holds f r) →
    ∃ v, ∃ f : D.high.Hom w v, D.holds f r

abbrev Proves {w : D.high.W} (p : Gate) (t : D.T.D w.val) (a : D.A.D w.val) :=
  ∀ ⦃v⦄ (f : D.high.Hom w v), ∃ u, ∃ g : D.high.Hom v u,
    D.V p (D.T.map (D.high.comp f g) t) (D.A.map (D.high.comp f g) a)

variable {D} (h : D.Rules) (s : D.Rich) {w v : D.high.W}
include h

theorem Rules.read_move (f : D.high.Hom w v) (a : D.A.D w.val) :
    (D.view h).move f (D.read a) = D.read (D.A.map f a) := (h.readMap f a).symm

theorem Rules.positive {p : Gate} {t : D.T.D w.val} {a : D.A.D w.val} (e : D.V p t a) :
    D.Proves (w:=w) p t a := fun v _ => ⟨v,D.high.unit v,h.keepV _ e⟩

theorem Rules.keepChallenge {i j : D.S.W} (f : D.S.Hom i j) {p t a} (e : D.challenge p t a) :
    D.challenge p (D.T.map f t) (D.A.map f a) := by
  cases p with
  | nand => exact ⟨h.keepV f e.1,h.keepV f e.2⟩
  | bar k p =>
    cases k
    · obtain ⟨x,z⟩ := e
      exact ⟨x,by rw [← h.mapN]; exact h.keepV f z⟩
    obtain ⟨x,z⟩ := e
    exact ⟨D.R.map f x,by rw [← h.mapR]; exact h.keepV f z⟩
  | _ => exact False.elim e

include s

theorem Rules.decideGate {p : Gate} {t : D.T.D w.val} {a : D.A.D w.val}
    (l : 0 < p.depth) (o : D.O p.depth t a) : D.Proves (w:=w) p t a ↔
    ∀ ⦃v⦄ (f : D.high.Hom w v), ¬D.challenge p (D.T.map f t) (D.A.map f a) := by
  constructor
  · intro b v f c
    obtain ⟨u,g,e⟩ := b f
    rw [Fibre.two,Fibre.two] at e
    exact (h.gate _ _ _ l (h.keepO g (h.keepO f o))).1 e (h.keepChallenge g c)
  intro b v f
  obtain ⟨u,g,j⟩ := s (w:=v) (.gate p (D.T.map f t) (D.A.map f a))
    (fun i => (h.gate _ _ _ l (h.keepO f o)).2 i (v.property _))
  refine ⟨u,g,?_⟩
  have e := b (D.high.comp f g)
  rw [Fibre.two,Fibre.two] at e ⊢
  exact Or.resolve_right j e

omit s in
theorem Rules.read_after {i j : D.S.W} (f : D.S.Hom i j) (a : D.A.D i) :
    (D.read (D.A.map f a)).n = (D.read a).n ∧
    (D.read (D.A.map f a)).r = D.R.map f ∘ (D.read a).r ∧
    (D.read (D.A.map f a)).c = D.F.map f ∘ (D.read a).c := by
  rw [h.readMap]; exact ⟨rfl,rfl,rfl⟩

theorem Rules.truth (p : Gate) {t : D.T.D w.val} {a : D.A.D w.val} (o : D.O p.depth t a) :
    D.Proves (w:=w) p t a ↔ (D.view h).low (D.view h).raw (w:=w) (D.read a) p.form := by
  induction p generalizing w t a with
  | eq i j =>
    constructor
    · intro b
      obtain ⟨u,g,e⟩ := b (D.high.unit w)
      have d := (h.eq _ _ _ _).mp e
      rw [(h.read_after _ _).1] at d
      exact d
    exact fun e => h.positive ((h.eq _ _ _ _).mpr e)
  | rel k i j =>
    constructor
    · intro b
      obtain ⟨u,g,e⟩ := b (D.high.unit w)
      have d := (h.rel _ _ _ _ _).mp e
      rw [(h.read_after _ _).1] at d
      exact d
    exact fun e => h.positive ((h.rel _ _ _ _ _).mpr e)
  | mem i j =>
    refine forall_congr' fun _ => forall_congr' fun _ => exists_congr fun _ => exists_congr fun _ => ?_
    rw [h.mem,h.readMap]; exact Iff.rfl
  | elem i j =>
    refine forall_congr' fun _ => forall_congr' fun _ => exists_congr fun _ => exists_congr fun _ => ?_
    rw [h.elem,h.readMap]; exact Iff.rfl
  | nand p q ip iq =>
    rw [h.decideGate s (w:=w) (p:=.nand p q) (Nat.zero_lt_succ _) o,Gate.form,Worlds.low]
    have l : p.depth ≤ (Gate.nand p q).depth := by rw [Gate.depth]; omega
    have r : q.depth ≤ (Gate.nand p q).depth := by rw [Gate.depth]; omega
    constructor
    · intro b v f e
      rw [h.read_move f,Worlds.low] at e
      obtain ⟨u,g,j⟩ := (ip (w:=v) (h.keepO f (h.mark o l))).mpr e.1 (D.high.unit v)
      obtain ⟨z,k,d⟩ := (iq (w:=v) (h.keepO f (h.mark o r))).mpr e.2 (D.high.comp (D.high.unit v) g)
      have y := b (D.high.comp f (D.high.comp (D.high.comp (D.high.unit v) g) k))
      rw [D.T.two,D.A.two] at y
      rw [D.T.two,D.A.two] at d
      apply y
      constructor
      · rw [D.T.two,D.A.two]; exact h.keepV _ j
      rw [D.T.two,D.A.two]; exact d
    intro b v f e
    apply b f
    rw [h.read_move f,Worlds.low]
    exact ⟨(ip (h.keepO f (h.mark o l))).mp (h.positive e.1),
      (iq (h.keepO f (h.mark o r))).mp (h.positive e.2)⟩
  | bar k p ih =>
    rw [h.decideGate s (w:=w) (p:=.bar k p) (Nat.zero_lt_succ _) o,Gate.form]
    have d := h.mark o (show p.depth ≤ (Gate.bar k p).depth from Nat.le_succ _)
    cases k
    · constructor
      · intro b v f n u g e
        rw [Worlds.move_number,← Worlds.move_comp,h.read_move,← h.readN] at e
        obtain ⟨z,j,c⟩ := (ih (w:=u) (h.newN (h.keepO (D.high.comp f g) d) n)).mpr e (D.high.unit u)
        apply b (D.high.comp (D.high.comp f g) (D.high.comp (D.high.unit u) j))
        refine ⟨n,?_⟩
        rw [D.T.two,D.A.two,← h.mapN]; exact c
      intro b v f e
      obtain ⟨n,c⟩ := e
      apply (D.view h).low_refute (b f n)
      rw [h.read_move,← h.readN]
      exact (ih (h.newN (h.keepO f d) n)).mp (h.positive c)
    constructor
    · intro b v f x u g e
      rw [Worlds.move_real,← Worlds.move_comp,h.read_move,← h.readR] at e
      obtain ⟨z,j,c⟩ := (ih (w:=u) (h.newR (h.keepO (D.high.comp f g) d) _)).mpr e (D.high.unit u)
      apply b (D.high.comp (D.high.comp f g) (D.high.comp (D.high.unit u) j))
      refine ⟨D.R.map (D.high.comp (D.high.unit u) j) (D.R.map g x),?_⟩
      rw [D.T.two,D.A.two,← h.mapR]; exact c
    intro b v f e
    obtain ⟨x,c⟩ := e
    apply (D.view h).low_refute (b f x)
    rw [h.read_move,← h.readR]
    exact (ih (h.newR (h.keepO f d) x)).mp (h.positive c)

theorem Rules.forbid (k : ℕ) (p : Low) (a : D.A.D w.val) :
    (∀ ⦃v⦄ (f : D.high.Hom w v), ¬D.block k p (D.A.map f a)) ↔
    (D.view h).full (w:=w) (D.read a) (Body.pi k (.base p)).form := by
  induction k generalizing w a with
  | zero =>
    constructor
    · intro b v f e
      obtain ⟨u,g,t,o⟩ := s (w:=v) (.prepare (Gate.matrix p).depth (D.A.map f a))
        (fun i => h.prepare _ i _ (v.property _))
      have r := (D.view h).full_keep g e
      rw [h.read_move f,h.read_move g] at r
      obtain ⟨z,j,d⟩ := (h.truth s (w:=u) (Gate.matrix p) o).mpr
        ((Gate.matrix_iff (D.view h) _ _).mpr r) (D.high.unit u)
      apply b (D.high.comp (D.high.comp f g) (D.high.comp (D.high.unit u) j))
      rw [D.A.two,D.A.two f g]
      exact ⟨_,h.keepO _ o,d⟩
    intro b v f e
    obtain ⟨t,o,j⟩ := e
    apply b f
    rw [h.read_move]
    exact (Gate.matrix_iff (D.view h) _ _).mp ((h.truth s _ o).mp (h.positive j))
  | succ k ih =>
    constructor
    · intro b v f y
      rw [h.read_move,← h.readF]
      apply (ih (w:=v) _).mp
      intro u g e
      apply b (D.high.comp f g)
      rw [D.A.two]
      exact ⟨D.F.map g y,by rwa [← h.mapF]⟩
    intro b v f e
    obtain ⟨y,j⟩ := e
    have d := b f y
    rw [h.read_move,← h.readF] at d
    exact (ih _).mpr d (D.high.unit v) (by rwa [D.A.one])

theorem Rules.member (p : Low) (a : D.A.D w.val) (x : D.R.D w.val) (e : D.useN p x a) :
    (D.view h).DefinesN (w:=w) (Body.pi 0 (.base p)).form (D.read a) x := by
  intro v f n
  rw [h.read_move,← h.readN,← h.forbid s (w:=v)]
  constructor
  · intro b u g j
    obtain ⟨z,k,c⟩ := b g
    have d := h.keepBlock k j
    rw [h.mapN,h.mapN,← D.A.two,← D.A.two] at d
    have r := e (D.high.comp f (D.high.comp g k)) n
    apply (h.duelN _ _ _ r).1 _ d
    rw [h.readN]
    change D.m n (D.R.map (D.high.comp g k) (D.R.map f x)) at c
    simpa only [Fibre.two] using! c
  intro b u g
  have r := e (D.high.comp f g) n
  obtain ⟨z,k,j⟩ := s (w:=u) (.member p _ _) (fun i => (h.duelN _ _ _ r).2 i (u.property _))
  have d := b (D.high.comp g k)
  simp only [Fibre.two,h.mapN] at d
  rw [holds,h.mapN,D.A.two f g,h.readN] at j
  exact ⟨z,k,by simpa only [Fibre.two] using! j.resolve_right d⟩

theorem Rules.element (k : ℕ) (p : Low) (a : D.A.D w.val) (y : D.F.D w.val) (e : D.useR k p y a) :
    (D.view h).DefinesR (w:=w) (Body.pi k (.base p)).form (D.read a) y := by
  apply (D.view h).raw_defines
  intro v f x
  rw [h.read_move,← h.readR,← h.forbid s (w:=v)]
  constructor
  · intro b u g j
    obtain ⟨z,l,c⟩ := b g
    have d := h.keepBlock l j
    rw [h.mapR,h.mapR,← D.A.two,← D.A.two] at d
    have r := e (D.high.comp f (D.high.comp g l)) (D.R.map l (D.R.map g x))
    apply (h.duelR _ _ _ _ r).1 _ d
    rw [h.readR]
    change D.u (D.R.map (D.high.comp g l) x) (D.F.map (D.high.comp g l) (D.F.map f y)) at c
    simpa only [Fibre.two] using! c
  intro b u g
  have r := e (D.high.comp f g) (D.R.map g x)
  obtain ⟨z,l,j⟩ := s (w:=u) (.element k p _ _) (fun i => (h.duelR _ _ _ _ r).2 i (u.property _))
  have d := b (D.high.comp g l)
  simp only [Fibre.two,h.mapR] at d
  rw [holds,h.mapR,D.A.two f g,h.readR] at j
  exact ⟨z,l,by simpa only [Fibre.two] using! j.resolve_right d⟩

open GapStudy.ThreeSort.Tagged

section Slots
omit h s
variable {S : Site} {M : Worlds S} {u v : S.W}

def Agree (M : Worlds S) {u : S.W} (a b : M.Args u) (d : ℕ) :=
  ∀ i, i < d → a.n i = b.n i ∧ a.r i = b.r i ∧ a.c i = b.c i

variable {a b : M.Args u} {d : ℕ}

theorem Agree.keep (e : Agree M a b d) (f : S.Hom u v) : Agree M (M.move f a) (M.move f b) d :=
  fun i l => ⟨congrArg _ (e i l).1,congrArg _ (e i l).2.1,congrArg _ (e i l).2.2⟩

theorem Agree.number (e : Agree M a b d) (x : M.N.D u) : Agree M (a.number x) (b.number x) d := by
  rintro (_|i) l
  · exact ⟨rfl,(e 0 l).2⟩
  exact ⟨(e i (by omega)).1,(e _ l).2⟩

theorem Agree.real (e : Agree M a b d) (x : M.R.D u) : Agree M (a.real x) (b.real x) d := by
  rintro (_|i) l
  · exact ⟨(e 0 l).1,rfl,(e 0 l).2.2⟩
  exact ⟨(e _ l).1,(e i (by omega)).2.1,(e _ l).2.2⟩

theorem Agree.full {p : Full} (e : Agree M a b (width p)) : M.full a p ↔ M.full b p := by
  obtain ⟨σ,t⟩ := M.write (depth p) (width p) a
  have r : M.Match (freeSlots (depth p)) σ b (width p) := by
    intro i l
    rw [← (e i l).1,← (e i l).2.1,← (e i l).2.2]
    exact t i l
  exact (Worlds.force_code p (free_fresh _) t).symm.trans (Worlds.force_code p (free_fresh _) r)
end Slots

omit s in
theorem Rules.name (d : ℕ) (a : (D.view h).Args w) :
    ∃ b : D.A.D w.val, Agree (D.view h) (u:=w) (D.read b) a d := by
  induction d generalizing a with
  | zero =>
    obtain ⟨b⟩ := (h.names w.val).2.2.1
    exact ⟨b,fun _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ d ih =>
    obtain ⟨b,e⟩ := ih ⟨a.n ∘ Nat.succ,a.r ∘ Nat.succ,a.c ∘ Nat.succ⟩
    refine ⟨D.number (D.real (D.fam b (a.c 0)) (a.r 0)) (a.n 0),?_⟩
    rw [h.readN,h.readR,h.readF]
    rintro (_|i) l
    · exact ⟨rfl,rfl,rfl⟩
    exact e i (Nat.lt_of_succ_lt_succ l)

/-- 只需给每个外部有限宽度取一次赋值名。 -/
theorem Rules.adequate : (D.view h).Adequate 1 := by
  constructor
  · intro p w a
    obtain ⟨b,e⟩ := h.name (width (.low p)) a
    obtain ⟨v,f,x,r⟩ := s (w:=w) (.makeN p.neg b) (fun i => h.makeN _ i _ (w.property _))
    refine ⟨v,f,x,?_⟩
    intro u g n
    have t := h.member s (w:=v) p.neg _ _ r g n
    rw [← h.read_move f] at t
    exact t.trans (((D.view h).group_correct true (.leaf p) _).trans
      ((((e.keep f).keep g).number n).full (p:=.low p)))
  intro p l w a
  obtain ⟨b,e⟩ := h.name (width p.full) a
  have z : (group true p).2.depth ≤ 0 := Nat.le_of_succ_le_succ (pack_depth p l)
  obtain ⟨k,q,j⟩ : ∃ k q, group true p = (k,Body.base q) := by
    cases t : group true p with
    | mk k d =>
      rw [t] at z
      cases d with
      | base q => exact ⟨_,_,rfl⟩
      | pi => exact (Nat.not_succ_le_zero _ z).elim
  obtain ⟨v,f,y,r⟩ := s (w:=w) (.makeR k q b) (fun i => h.makeR _ _ i _ (w.property _))
  refine ⟨v,f,y,?_⟩
  intro u g x
  have t := h.element s (w:=v) k q _ _ r g x
  rw [← h.read_move f] at t
  have m := (D.view h).group_correct true p
    ((((D.view h).move g ((D.view h).move f (D.read b)))).real x)
  rw [pack,j] at m
  exact t.trans (m.trans ((((e.keep f).keep g).real x).full (p:=p.full)))
end R5NewStation.Table
