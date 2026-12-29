import OrdinalBridge.FairSeed

/-! The first non-public request that can cut a newborn name has time
6555. No evaluation of the recursively defined Fair graph is needed. -/
set_option autoImplicit false
namespace OrdinalBridge.Deeper
open OmegaY.PTO OmegaY.Keys OneY.PairPTO Source.Schedule
open FairSeed (diag first_edge)
noncomputable section
variable {k n m x y : ℕ} {s : Fair.Stage (k+1) 1}

theorem inverse (n : ℕ) : code (split n).1 (split n).2 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [split]
    generalize e : split n = r at ih ⊢
    obtain ⟨i,j⟩ := r
    cases j with
    | zero =>
      change code 0 (i+1) = _
      change code i 0 = n at ih
      simp only [code,Nat.zero_add,Nat.add_zero] at ih ⊢
      rw [Source.Schedule.start]; omega
    | succ j =>
      change code (i+1) j = _
      change code i (j+1) = n at ih
      unfold code at *
      rw [show i+1+j=i+(j+1) by omega]; omega

theorem code_mono {a b c d : ℕ} (i : a ≤ c) (j : b ≤ d) : code a b ≤ code c d := by
  have s : Monotone Source.Schedule.start := monotone_nat_of_le_succ (by intro n;rw [Source.Schedule.start];omega)
  exact Nat.add_le_add (s (Nat.add_le_add i j)) i

theorem earliest (m : ℕ) (x : 2 ≤ (Source.schedule m).c)
    (p : 3 ≤ (split (Source.schedule m).p).1) : 6555 ≤ m := by
  let n := (split m).2
  let u := (split n).2
  let v := (split n).1
  change 2 ≤ (split u).1 at x
  change 3 ≤ (split v).1 at p
  have xp : code 2 0 ≤ u := (code_mono x (Nat.zero_le _)).trans_eq (inverse u)
  have pp : code 3 0 ≤ v := (code_mono p (Nat.zero_le _)).trans_eq (inverse v)
  have w : code (code 3 0) (code 2 0) ≤ n := (code_mono pp xp).trans_eq (inverse n)
  have t : code 0 (code (code 3 0) (code 2 0)) ≤ m :=
    (code_mono (Nat.zero_le _) w).trans_eq (inverse m)
  exact t

structure Front (s : Fair.Stage (k+1) 1) (m : ℕ) : Prop where
  size : s.n = m+2
  left : s.pos 0 = m
  right : s.pos 1 = m+1
  top : ∀ {i x y}, s.A i (high (k+1) ℕ) x y → x=m

theorem Front.early (g : Front s m) (l : x < s.n) (a : 2 ≤ x) : s.pos x < m := by
  have N := g.size
  have b := s.slot l
  have u : s.pos x ≠ m := fun e => (by have := s.unique l (by omega : 0<s.n) (e.trans g.left.symm);omega)
  have v : s.pos x ≠ m+1 := fun e => (by have := s.unique l (by omega : 1<s.n) (e.trans g.right.symm);omega)
  omega

theorem Front.public (g : Front s m) (h : m<6555) (w : Fair.Live (k+1) 1) (e : w.s=s) :
    (Fair.choose w (Source.schedule m)).x=0 ∧ (Fair.choose w (Source.schedule m)).y=1 := by
  subst s
  have N := g.size
  unfold Fair.choose
  split
  · rename_i ok
    let a := Source.schedule m
    change a.c=0 ∧ a.u=1
    let q := Fair.unpack (k+1) a.p
    have t : w.s.A a.k (mapKey w.s.pos q) (w.s.pos a.c) (w.s.pos a.u) := ok.2.2.2
    obtain ⟨_,fit,l,r⟩ := w.s.good.valid t
    have c : a.c=0 := by
      by_contra ne
      have one : a.c ≠ 1 := by intro e;rw [e,g.right] at l;omega
      have p := g.early ok.1 (show 2 ≤ a.c by omega)
      cases f : (split a.p).1 with
      | zero =>
        have z : (mapKey w.s.pos q) 0 = ⊤ := by
          apply WithTop.map_eq_top_iff.mpr
          change Fair.coord (split a.p).1 = _
          rw [f];rfl
        have b : mapKey w.s.pos q = high (k+1) ℕ := by
          funext i
          exact top_le_iff.mp (z.symm.trans_le (fit.1 (Fin.zero_le i)))
        rw [b] at t
        exact p.ne (g.top t)
      | succ j =>
        have z : (mapKey w.s.pos q) 0 = ↑(w.s.pos j) := by
          change WithTop.map w.s.pos (Fair.coord (split a.p).1) = _
          rw [f]; rfl
        have u : w.s.pos j < m := (fit.2 _ _ z).trans_lt p
        have j0 : j≠0 := by intro e;rw [e,g.left] at u;omega
        have j1 : j≠1 := by intro e;rw [e,g.right] at u;omega
        exact h.not_ge (earliest m (show 2≤a.c by omega)
          (show 3 ≤ (split a.p).1 by rw [f];omega))
    rw [c,g.left] at l
    exact ⟨c,w.s.unique ok.2.1 (by omega : 1<w.s.n) (by rw [g.right];omega)⟩
  exact ⟨rfl,rfl⟩

theorem Front.advance (g : Front s m) (d : s.Move) (x : d.x=0) (y : d.y=1) :
    Front d.result (m+1) := by
  have a : d.c=m := by rw [Fair.Stage.Move.c,x,g.left]
  have b : d.u=m+1 := by rw [Fair.Stage.Move.u,y,g.right]
  have N := g.size
  have h : d.i=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (s.good.valid d.ok.2.2.2).1)
  refine ⟨?_,?_,?_,?_⟩
  · change s.n+(d.u-d.c)=_
    omega
  · rw [d.position (by omega),g.left,a,b,old_cut (Nat.lt_succ_self _)]
  · rw [d.position (by omega),g.right,a,b,old_ge (Nat.le_succ _)]
    omega
  intro i u v t
  obtain ⟨_,z,f,e⟩ := t
  have z' := le_antisymm e (le_high _)
  cases f with
  | @retain u v t old =>
    have eq : t=high (k+1) ℕ := by
      funext r
      exact WithTop.map_eq_top_iff.mp (show (mapKey (OmegaY.PTO.old d.c d.u) t) r = ⊤ by rw [←z'];rfl)
    rw [eq] at old
    rw [g.top old,a,b,old_cut (Nat.lt_succ_self _)]
  | internal q l =>
    rw [←z'] at q
    have p := (s.good.valid q).2.2.1
    rw [g.top q] at p
    omega
  | endpoint _ u =>
    rw [h] at u
    rcases u with l|⟨_,l⟩
    · omega
    exact (l.not_ge ((le_high _).trans_eq z')).elim

theorem front (k m : ℕ) (h : m ≤ 6555) : Front (Fair.atTime (k+1) 0 m) m := by
  induction m with
  | zero => exact ⟨rfl,rfl,rfl,fun t => t.2.2.1⟩
  | succ m ih =>
    have g := ih (by omega)
    obtain ⟨a,b⟩ := g.public h (Fair.run _ _ _) rfl
    exact g.advance _ a b

#print axioms earliest
#print axioms Front.public
#print axioms front
end
end OrdinalBridge.Deeper
