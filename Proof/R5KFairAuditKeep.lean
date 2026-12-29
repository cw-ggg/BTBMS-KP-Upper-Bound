import R5KFairCompile

/-! Local embeddings of the actual code space. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairAudit
open R5KLowerGap R5KLowerRestart.FairRun R5KFairCompile

variable {w v : World} {x y : Obj} {q : ℕ} {f : X → X}

def E : Obj → Obj → Prop := Prod.Lex (· < ·) (List.Shortlex (· < ·))
def lexBody : Body := fun _ _ => E

theorem well (o : OrderD) : WellFounded E := by
  have early (x : D) : Acc (· < ·) x.val := by
    induction x using o.wf.induction with
    | h x ih => exact .intro _ (fun y l => ih ⟨y,l.trans x.property⟩ l)
  have full : WellFounded ((· < ·) : X → X → Prop) := by
    refine ⟨fun x => .intro _ (fun y l => early ⟨y,l.trans_le ?_⟩)⟩
    exact route.greatest x
  exact Nat.lt_wfRel.wf.prod_lex (List.Shortlex.wf full)

theorem apart (h : x ≠ y) : E x y ∨ E y x := by
  unfold E
  rw [Prod.lex_def, Prod.lex_def, List.shortlex_def, List.shortlex_def]
  rcases lt_trichotomy x.1 y.1 with l|e|l
  · exact .inl (.inl l)
  · rcases lt_trichotomy x.2.length y.2.length with l|d|l
    · exact .inl (.inr ⟨e,.inl l⟩)
    · rcases lt_trichotomy x.2 y.2 with l|eq|l
      · exact .inl (.inr ⟨e,.inr ⟨d,(List.lt_iff_lex_lt ..).mp l⟩⟩)
      · exact False.elim (h (Prod.ext e eq))
      exact .inr (.inr ⟨e.symm,.inr ⟨d.symm,(List.lt_iff_lex_lt ..).mp l⟩⟩)
    exact .inr (.inr ⟨e.symm,.inl l⟩)
  exact .inr (.inl l)

def ExtOn (R : Obj → Obj → Prop) (U : Obj → Prop) := ∀ ⦃x y⦄, U x → U y →
    (∀ z, U z → (R z x ↔ R z y)) → x = y

theorem extOn (o : OrderD) (U : Obj → Prop) : ExtOn E U := by
  intro x y a b h
  by_contra ne
  rcases apart ne with t|t
  · exact (well o).irrefl.irrefl _ ((h x a).mpr t)
  exact (well o).irrefl.irrefl _ ((h y b).mp t)

theorem lexMap (k : Keep w v q f) (a : Avail w x) (b : Avail w y) :
    E (shift f x) (shift f y) ↔ E x y := by
  have lists (u t : List X) (l : ∀ z ∈ u, z ∈ w.S) (r : ∀ z ∈ t, z ∈ w.S) :
      List.Lex (· < ·) (u.map f) (t.map f) ↔ List.Lex (· < ·) u t := by
    induction u generalizing t with
    | nil => cases t <;> simp
    | cons i u ih =>
      cases t with
      | nil => simp
      | cons j t =>
        have inc : StrictMonoOn f (↑w.S : Set X) := fun _ m _ n => k.mono (whole m) (whole n)
        have m := l i List.mem_cons_self
        have n := r j List.mem_cons_self
        rw [List.map_cons,List.map_cons,List.cons_lex_cons_iff,List.cons_lex_cons_iff,
          inc.lt_iff_lt m n, inc.injOn.eq_iff m n,ih t (fun z h => l _ (.tail _ h))
          (fun z h => r _ (.tail _ h))]
  simp only [E,Prod.lex_def,List.shortlex_def,shift,List.length_map,lists _ _ a b]

theorem moved (q : ℕ) : ∃ (w v : World) (f : X → X) (x : Obj),
    Pay w q ∧ Keep w v q f ∧ v.d < w.d ∧ v.A = w.A ∧ Avail w x ∧
    shift f x ≠ x ∧ ¬Function.Injective f ∧ (∀ z, Avail v z → ∃ t, Avail w t ∧ shift f t = z) := by
  obtain ⟨p,d,lt,_,e⟩ := graph.pair q
  let w : World := ⟨d,{p.val},by simpa using (show p.val < d.val from lt),{0},q⟩
  have m : p.val ∈ w.S := Finset.mem_singleton_self _
  obtain ⟨u,f,k,h,eq,a,_⟩ := reflect (w := w) m e q
  have l := u.below _ (k.mem (whole m))
  let v : World := {u with S := {f p.val}, below := by simpa using l}
  have j : Keep w v q f := by
    refine ⟨⟨?_,k.mono,k.left,k.nums,k.reg,k.inside⟩,k.terminal⟩
    intro t hv
    exact Finset.mem_singleton.mpr (congrArg f (Finset.mem_singleton.mp hv.1))
  let g : X → X := fun _ => f p.val
  have same {t : X} (b : t ∈ w.S) : g t = f t :=
    congrArg f (Finset.mem_singleton.mp b).symm
  have jg : Keep w v q g := by
    refine ⟨⟨?_,?_,?_,j.nums,j.reg,?_⟩,?_⟩
    · intro t b; rw [same b.1]; exact j.mem b
    · intro t r b c s; have z := j.mono b c s; rwa [← same b.1,← same c.1] at z
    · intro t b; rw [same b.1]; exact j.left b
    · intro t r i b c d e; have z := j.inside b c d e; rwa [← same b.1,← same c.1] at z
    intro t i b; rw [same b]; exact j.terminal b
  refine ⟨w,v,g,(0,[p.val]),⟨_,m,e⟩,jg,h.lt,a,?_,?_,?_,?_⟩
  · intro z hz; exact Finset.mem_singleton.mpr (List.mem_singleton.mp hz)
  · intro r
    have s : f p.val = p.val := by simpa [shift,g] using r
    exact (l.trans_eq eq).ne s
  · intro inj; exact (l.trans_eq eq).ne (inj (a₁ := f p.val) (a₂ := p.val) rfl)
  intro z hz
  refine ⟨(z.1,z.2.map (fun _ => p.val)),?_,?_⟩
  · intro i b
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp b
    exact m
  simp only [shift,List.map_map]
  exact Prod.ext rfl ((List.map_congr_left (g := id) (fun i hi =>
    (Finset.mem_singleton.mp (hz i hi)).symm)).trans (List.map_id _))

def Joint (w v : World) (z : Obj) := Avail w z ∨ Avail v z

theorem rigid {R : Obj → Obj → Prop} (wf : {x | Avail w x}.WellFoundedOn R) (k : Keep w v q f)
    (ext : ExtOn R (Joint w v))
    (down : ∀ z t, Joint w v z → Avail w t → R z t → Avail w z)
    (forth : ∀ z t, Avail w z → Avail w t → R z t → R (shift f z) (shift f t))
    (back : ∀ z t, Joint w v z → Avail w t → R z (shift f t) →
      ∃ u, Avail w u ∧ R u t ∧ shift f u = z) (a : Avail w x) : shift f x = x := by
  refine wf.induction (x := x) (P := fun t => shift f t = t) a ?_
  intro x a ih
  refine ext (.inr (available k a)) (.inl a) ?_
  intro z m
  constructor
  · intro e
    obtain ⟨u,b,r,s⟩ := back z x m a e
    rwa [← s,ih u b r]
  intro r
  have b := down z x m a r
  have e := forth z x b a r
  rwa [ih z b r] at e

theorem noClosedTransport (R : Obj → Obj → Prop) (wf : ∀ w, {x | Avail w x}.WellFoundedOn R)
    (ext : ∀ w v, ExtOn R (Joint w v))
    (closed : ∀ w v z t, Joint w v z → Avail w t → R z t → Avail w z)
    (transport : ∀ w v f, Keep w v 1 f → ∀ z t, Avail w z → Avail w t →
      (R (shift f z) (shift f t) ↔ R z t)) : False := by
  obtain ⟨w,v,f,x,_,k,_,_,a,ne,_,surj⟩ := moved 1
  apply ne
  refine rigid (wf w) k (ext w v) (closed w v) (fun z t b c => (transport w v f k z t b c).mpr) ?_ a
  intro z t m c e
  have b := closed v w z _ (Or.symm m) (available k c) e
  obtain ⟨u,d,rfl⟩ := surj z b
  exact ⟨u,d,(transport w v f k u t d c).mp e,rfl⟩
end R5KFairAudit
