import R5KFairEnlargePaid

/-! A single source request for a finite initial piece of an interleaving. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairEnlarge.Series
open Function
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded

variable {T : Type} (W : Relation T)

def Piece (w n f : T) := Graph.OnDomain W f n ∧ allIn W n fun i =>
  (Index.Zero W i → Graph.Entry W f i i) ∧
  allIn W n fun j => Check.Succ W i j →
    (Index.Zero W i → Graph.Entry W f j w) ∧
    allIn W n fun k => Check.Succ W j k →
      valueIn W f i fun u => valueIn W f k fun v => Check.Succ W u v

set_option maxHeartbeats 800000 in
theorem piece_small {d i j k : ℕ} (a : i < d) (b : j < d) (c : k < d) :
    Small d (fun _ V σ => Piece V (σ i) (σ j) (σ k)) := by
  unfold Piece valueIn
  repeat' first | apply Small.onDomain <;> omega | apply Small.pair <;> omega |
    apply Small.entry <;> omega | apply Small.succ <;> omega | apply Small.empty <;> omega | bound_step

def req := (piece_small (d := 3) (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)).form

theorem mat : Matrix true req := Small.mat _
theorem fresh : ¬req.free false 3 := fun h => Nat.lt_irrefl _ ((piece_small (d := 3) (i := 2)
  (j := 0) (k := 1) (by decide) (by decide) (by decide)).choose_spec.2.1 _ h)
theorem source : Source.Base (Schema.collect req) := .collect mat fresh

def CheckPiece (z f : T) := someIn W z fun w => NumberSet W w ∧ someIn W w fun n => Piece W w n f

theorem check_small : Small 2 (fun _ V σ => CheckPiece V (σ 1) (σ 0)) := by
  unfold CheckPiece
  repeat' first | apply Small.numberSet <;> omega | apply piece_small <;> omega | bound_step

def trim := check_small.form
theorem cut_fresh : ¬trim.free false 2 := fun h => Nat.lt_irrefl _ (check_small.choose_spec.2.1 _ h)
theorem cut_source : Source.Base (.ex 2 (Source.sep trim)) := .separate check_small.mat cut_fresh

abbrev Sat (σ : ℕ → T) (p : Formula) := p.Real W (fun _ => True) σ (fun _ _ => False)
theorem req_read (σ : ℕ → T) (x f : T) : Sat W (update (update σ 0 x) 1 f) req ↔ Piece W (σ 2) x f := by
  simp [Sat,req,Small.spec]

theorem trim_read (σ : ℕ → T) : Sat W σ (.ex 2 (Source.sep trim)) ↔
    ∃ c, ∀ f, Mem W f c ↔ Mem W f (σ 1) ∧ CheckPiece W (σ 1) f := by
  rw [Sat,Source.sep_real cut_fresh,real_select cut_fresh]
  simp [trim,Small.spec]

structure Blocks (w c : T) (N H : ℕ → T) : Prop where
  ext : ∀ {x y}, (∀ t, Mem W t x ↔ Mem W t y) → x = y
  inj : Injective N
  mem : ∀ x n, Mem W x (N n) ↔ ∃ i < n, N i = x
  low : ∀ x, Mem W x w ↔ ∃ i, N i = x
  high : ∀ x, Mem W x c ↔ Mem W x w ∨ ∃ i, H i = x
  start : H 0 = w
  succ : ∀ i, Check.Succ W (H i) (H (i+1))
  unique : ∀ x, NumberSet W x → x = w
  numbers : NumberSet W w

variable {W} {w c f : T} {N H : ℕ → T}

def value (N H : ℕ → T) (i : ℕ) := if i%2 = 0 then N (i/2) else H (i/2)

def Exact (W : Relation T) (N H : ℕ → T) (f : T) (n : ℕ) :=
  ∀ p, Mem W p f ↔ ∃ i < n, Graph.Pair W p (N i) (value N H i)

namespace Blocks
variable (s : Blocks W w c N H)
include s

theorem zero : Index.Zero W (N 0) := by
  intro x m; obtain ⟨_,l,_⟩ := (s.mem _ _).mp m; omega

theorem zero_iff (i : ℕ) : Index.Zero W (N i) ↔ i = 0 := by
  refine ⟨fun h => ?_,fun e => e.symm ▸ s.zero⟩
  by_contra u; exact h _ ((s.mem _ _).mpr ⟨0,by omega,rfl⟩)

theorem next (i : ℕ) : Check.Succ W (N i) (N (i+1)) := by
  intro x; rw [s.mem,s.mem,Nat.exists_lt_succ_right,eq_comm (a := x)]

theorem next_eq {i j : ℕ} (h : Check.Succ W (N i) (N j)) : j = i+1 :=
  s.inj (s.ext (fun x => (h x).trans (s.next _ x).symm))

theorem step (i : ℕ) : Check.Succ W (value N H i) (value N H (i+2)) := by
  unfold value; rw [show (i+2)%2=i%2 by omega,show (i+2)/2=i/2+1 by omega]
  split; exact s.next _; exact s.succ _

theorem at_num (i : ℕ) : Mem W (N i) w := (s.low _).mpr ⟨_,rfl⟩

theorem read {n} (h : Piece W w (N n) f) (i : ℕ) (l : i < n) :
    Graph.Entry W f (N i) (value N H i) := by
  have m (j) (k : j < n) := (s.mem _ n).mpr ⟨j,k,rfl⟩
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => exact (h.2 _ (m 0 l)).1 s.zero
    | 1 =>
      change Graph.Entry W f (N 1) (H 0)
      rw [s.start]; exact ((h.2 _ (m 0 (by omega))).2 _ (m 1 l) (s.next _)).1 s.zero
    | j+2 =>
      have b := ((h.2 _ (m j (by omega))).2 _ (m (j+1) (by omega)) (s.next _)).2 _ (m _ l) (s.next _)
      rw [value_iff] at b
      obtain ⟨u,e,r⟩ := b; obtain ⟨v,t,d⟩ := (value_iff ..).mp r
      have a := h.1.single e (ih j (by omega) (by omega)); subst u
      rw [s.ext (x := v) (y := value N H (j+2)) (fun x => (d x).trans (s.step j x).symm)] at t
      exact t

theorem piece {n} (h : Exact W N H f n) (pairs : ∀ x y, ∃ z, Graph.Pair W z x y) :
    Piece W w (N n) f := by
  have a (i) (l : i < n) : Graph.Entry W f (N i) (value N H i) := by
    obtain ⟨p,j⟩ := pairs (N i) (value N H i); exact ⟨_,(h p).mpr ⟨_,l,j⟩,j⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p m; obtain ⟨i,l,e⟩ := (h _).mp m; exact ⟨_,_,(s.mem _ _).mpr ⟨_,l,rfl⟩,e⟩
  · intro x m; obtain ⟨i,l,rfl⟩ := (s.mem _ _).mp m
    refine ⟨_,a i l,?_⟩
    rintro y ⟨p,b,e⟩; obtain ⟨j,_,k⟩ := (h p).mp b
    obtain ⟨u,v⟩ := e.injective k; rw [s.inj u]; exact v
  intro x m; obtain ⟨i,l,rfl⟩ := (s.mem _ _).mp m
  constructor
  · intro h; obtain rfl := (s.zero_iff _).mp h; exact a _ l
  intro y b e; obtain ⟨j,t,rfl⟩ := (s.mem _ _).mp b; obtain rfl := s.next_eq e
  constructor
  · intro h; obtain rfl := (s.zero_iff _).mp h; rw [← s.start]; exact a _ t
  intro z b e; obtain ⟨k,u,rfl⟩ := (s.mem _ _).mp b; obtain rfl := s.next_eq e
  exact (value_iff ..).mpr ⟨_,a _ l,(value_iff ..).mpr ⟨_,a _ u,s.step _⟩⟩

end Blocks

structure Forms (W : Relation T) : Prop where
  pair : ∀ σ, Sat W σ (.ex 2 Small.pairing.form)
  union : ∀ σ, Sat W σ (.ex 1 Small.union.form)
  cut : ∀ σ, Sat W σ (.ex 2 (Source.sep trim))

namespace Forms
variable (h : Forms W)
include h

theorem double (x y : T) : ∃ z, Graph.Double W z x y := by
  simpa [Sat,Formula.Real,Small.spec] using h.pair (update (fun _ => x) 1 y)

theorem ordered (x y : T) : ∃ z, Graph.Pair W z x y := by
  obtain ⟨a,j⟩ := h.double x x; obtain ⟨b,k⟩ := h.double x y; obtain ⟨z,e⟩ := h.double a b
  exact ⟨z,a,b,j,k,e⟩

theorem flat (x : T) : ∃ z, ∀ p, Mem W p z ↔ ∃ u, Mem W u x ∧ Mem W p u := by
  simpa [Sat,Formula.Real,Small.spec] using h.union (fun _ => x)

theorem insert (x y : T) : ∃ z, ∀ p, Mem W p z ↔ Mem W p x ∨ p = y := by
  obtain ⟨a,j⟩ := h.double y y; obtain ⟨b,k⟩ := h.double x a; obtain ⟨z,e⟩ := h.flat b
  refine ⟨z,fun p => ?_⟩
  rw [e]; constructor
  · rintro ⟨u,g,m⟩; rcases (k _).mp g with rfl|rfl
    · exact .inl m
    exact .inr (((j _).mp m).elim id id)
  rintro (m|rfl)
  · exact ⟨_,(k _).mpr (.inl rfl),m⟩
  exact ⟨_,(k _).mpr (.inr rfl),(j _).mpr (.inl rfl)⟩

theorem total (s : Blocks W w c N H) (x : T) (m : Mem W x w) : ∃ y, Piece W w x y := by
  obtain ⟨n,rfl⟩ := (s.low _).mp m
  suffices t : ∃ y, Exact W N H y n by obtain ⟨y,e⟩ := t; exact ⟨_,s.piece e h.ordered⟩
  clear m
  induction n with
  | zero => exact ⟨N 0,fun p => iff_of_false (s.zero p) (by simp)⟩
  | succ n ih =>
    obtain ⟨y,t⟩ := ih; obtain ⟨p,u⟩ := h.ordered (N n) (value N H n)
    obtain ⟨z,r⟩ := h.insert y p
    refine ⟨z,fun q => ?_⟩
    rw [r,t,Nat.exists_lt_succ_right]
    refine or_congr Iff.rfl ⟨fun e => e.symm ▸ u,?_⟩
    rintro ⟨a,b,i,j,l⟩; obtain ⟨d,e,i',j',l'⟩ := u
    have e₁ := s.ext (x := a) (y := d) (fun x => (i x).trans (i' x).symm)
    have e₂ := s.ext (x := b) (y := e) (fun x => (j x).trans (j' x).symm)
    subst d e; exact s.ext (fun x => (l x).trans (l' x).symm)

theorem force (s : Blocks W w c N H) (col : Sat W (fun _ => w) (Schema.collect req)) :
    ∃ f, Graph.Surj W f w c := by
  obtain ⟨z,r⟩ := (Schema.collect_real mat fresh).mp col (by
    intro x m; obtain ⟨y,p⟩ := h.total s x m; exact ⟨_,(req_read ..).mpr p⟩)
  obtain ⟨b,j⟩ := h.insert z w
  obtain ⟨d,k⟩ := (trim_read W (fun _ => b)).mp (h.cut _)
  obtain ⟨u,e⟩ := h.flat d
  have clean (p) (m : Mem W p u) : ∃ i, Graph.Pair W p (N i) (value N H i) := by
    obtain ⟨f,g,a⟩ := (e _).mp m
    obtain ⟨_,v,_,t,x,l,y⟩ := (k _).mp g
    obtain rfl := s.unique v t
    obtain ⟨n,rfl⟩ := (s.low _).mp l
    obtain ⟨x,v,o,P⟩ := y.1.1 _ a
    obtain ⟨i,q,rfl⟩ := (s.mem _ _).mp o
    have eq := y.1.single (show Graph.Entry W f (N i) v from ⟨_,a,P⟩) (s.read y i q)
    exact ⟨i,eq ▸ P⟩
  have atI (i) : Graph.Entry W u (N i) (value N H i) := by
    obtain ⟨f,t,q⟩ := r _ (s.at_num (i+1))
    have y := (req_read W (fun _ => w) _ f).mp q
    have a : Mem W f d := (k _).mpr ⟨(j _).mpr (.inl t),_,(j _).mpr (.inr rfl),s.numbers,_,s.at_num _,y⟩
    obtain ⟨p,m,P⟩ := s.read y i (Nat.lt_succ_self _)
    exact ⟨_,(e _).mpr ⟨_,a,m⟩,P⟩
  refine ⟨u,⟨?_,?_⟩,?_⟩
  · intro p m; obtain ⟨i,y⟩ := clean p m; exact ⟨_,_,s.at_num _,y⟩
  · intro x m; obtain ⟨i,rfl⟩ := (s.low _).mp m
    refine ⟨_,atI i,?_⟩
    rintro y ⟨p,m,P⟩; obtain ⟨j,Q⟩ := clean p m
    obtain ⟨a,b⟩ := P.injective Q; rw [s.inj a]; exact b
  intro y; rw [s.high,s.low]; constructor
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨_,by simpa [value] using atI (2*i)⟩
    exact ⟨_,by simpa [value,show (2*i+1)/2 = i by omega] using atI (2*i+1)⟩
  rintro ⟨_,p,m,P⟩; obtain ⟨i,Q⟩ := clean p m
  rw [(P.injective Q).2,value]; split
  · exact .inl ⟨_,rfl⟩
  exact .inr ⟨_,rfl⟩

end Forms
end R5KFairEnlarge.Series
