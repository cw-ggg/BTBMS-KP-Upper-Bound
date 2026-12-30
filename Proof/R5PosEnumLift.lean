import R5PosEnumNormal
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
noncomputable section
namespace R5Pos.Enum
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep Zeta
open scoped Ordinal
variable {F : Base}
variable {x a b y h : Expr} {c : Column} {n v i j k : ℕ} {w : GlobalWO} {θ : Ordinal.{0}}

def Lift (f : Ordinal.{0} → Ordinal.{0}) (w : GlobalWO) (i : ℕ) (a : Expr) :=
  ∀ {k : ℕ} {b : Expr}, a.columns <+: b.columns → Solid b →
    b.columns.length = k*2+(slot i+1) → ∀ x z : BTBMS.Std,
    enc z.val = Zeta.insert i k b (enc x.val) → f (rk w x) ≤ rk w z

theorem fixed {f : Ordinal.{0} → Ordinal.{0}} (reg : Order.IsNormal f) (j : Lift f w i a) (s : a.columns <+: b.columns) (p : Solid b)
    (l : b.columns.length = k*2+(slot i+1)) (z : BTBMS.Std)
    (e : enc z.val = Zeta.control i b) : f (rk w z) = rk w z := by
  letI := w
  have g := generated_of_std z.property
  rw [e] at g
  have q := control_read (generated g (R4Prefix.columns g (show b.columns <+: (Zeta.control i b).columns from List.prefix_append ..))) p l
  have std (m : ℕ) : ∃ y : BTBMS.Std, enc y.val = Zeta.copies i b k m := by
    obtain ⟨x,u,t⟩ := (generated_iff _).mp (hit g (q m))
    exact ⟨⟨x,u⟩,t⟩
  choose a t using std
  have r (m : ℕ) : Raw.fs (enc z.val) m = some (enc (a m).val) := by rw [e,t,q]
  have u := limit_eq w z (show enc z.val = b.snoc ((head (slot i) .nil).snoc 1 .nil) from e) a r
  apply le_antisymm _ reg.strictMono.le_apply
  rw [u,reg.map_iSup Ordinal.bddAbove_of_small]
  exact Ordinal.iSup_le fun m => (j s p l (a m) (a (m+1)) (by rw [t,t,Zeta.copies])).trans (Ordinal.le_iSup _ (m+1))

/-- 对任意有限个较低层，取其中最大层的不动点即可。 -/
theorem family {u v : Ordinal.{0}}
    (bound : ∀ t < θ, ∃ r, u ≤ r ∧ r ≤ v ∧ F.level t r = r) (pos : θ ≠ 0) :
    Ordinal.nfpFamily (F.lower θ) u ≤ v := by
  apply le_of_not_gt
  intro h
  obtain ⟨l,q⟩ := Ordinal.lt_nfpFamily_iff.mp h
  have maxL (s : List (Set.Iio θ)) : ∃ t < θ, ∀ i ∈ s, i.val ≤ t := by
    induction s with
    | nil => exact ⟨0,pos.bot_lt,by simp⟩
    | cons i s ih =>
      obtain ⟨t,h,m⟩ := ih
      refine ⟨max i.val t,max_lt i.property h,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact le_max_left ..
      exact (m j hj).trans (le_max_right ..)
  obtain ⟨t,ht,m⟩ := maxL l
  obtain ⟨r,u0,u1,f⟩ := bound t ht
  apply q.not_ge
  refine le_trans ?_ u1
  clear q
  induction l with
  | nil => exact u0
  | cons i s ih =>
    exact ((F.regular _).monotone (ih (fun j h => m j (List.mem_cons_of_mem i h)))).trans_eq
      (F.descend f (m i List.mem_cons_self))

theorem lift_of_marker {f : Ordinal.{0} → Ordinal.{0}} (reg : Order.IsNormal f)
    {next : Ordinal.{0} → Ordinal.{0}} (mono : Monotone next)
    (eqn : ∀ a, f (Order.succ a) = next (Order.succ (f a)))
    (initial : ∀ z : BTBMS.Std, enc z.val = a → f 0 ≤ rk w z)
    (marker : ∀ u z : BTBMS.Std, a.columns <+: (enc u.val).columns → Solid (enc u.val) →
      enc z.val = mark (slot i) (enc u.val) → next (Order.succ (rk w u)) ≤ rk w z) :
    Lift f w i a := by
  intro k b pre s0 len x z eq
  letI := w
  induction x using w.wf.induction generalizing z with
  | h x ih =>
    have gx := generated_of_std x.property
    have gz := generated_of_std z.property
    rw [eq] at gz
    cases e : enc x.val with
    | nil =>
      have zero := Vertical.empty_rank w x e
      rw [e] at eq
      rw [zero]
      obtain ⟨v,h,t⟩ := (generated_iff _).mp (generated (generated_of_std z.property)
        (R4Prefix.columns (generated_of_std z.property) (show a.columns <+: (enc z.val).columns by rw [eq];exact pre)))
      apply (initial ⟨v,h⟩ t).trans;apply path_le;apply R4Prefix.columns (generated_of_std z.property)
      change (enc v).columns <+: _;rw [t,eq];exact pre
    | snoc t0 c =>
      have nx : enc x.val ≠ .nil := by rw [e];simp
      cases c with
      | nil =>
        obtain ⟨y,hy⟩ := children x 0
        have ey : enc x.val = (enc y.val).snoc .nil := by rw [e,Raw.fs,run] at hy;rw [e,Option.some.inj hy]
        have l : y.val < x.val := (lt_iff _ _).mp (fs_lt gx nx hy)
        rw [ey,empty] at gz eq
        have g : Generated (Zeta.insert i k b (enc y.val)) := generated gz (Archive.atom gz
          (.columns (by rw [mark,Expr.columns];exact List.prefix_append ..)))
        obtain ⟨v,h,t⟩ := (generated_iff _).mp g
        have bd := ih y l ⟨v,h⟩ t
        have u := marker ⟨v,h⟩ z (by
          change a.columns <+: (enc v).columns;rw [t];apply pre.trans
          rw [Zeta.insert,Expr.columns_append];exact List.prefix_append ..)
          (by change Solid (enc v);rw [t];exact solid _ _ _ s0)
          (by change enc z.val = mark _ (enc v);rw [t];exact eq)
        apply (reg.monotone (succ_le w x y ey)).trans
        rw [eqn]
        exact (mono (Order.succ_le_succ bd)).trans u
      | snoc c v h =>
        choose s q using children x
        rw [limit_eq w x e s q,reg.map_iSup Ordinal.bddAbove_of_small]
        apply Ordinal.iSup_le
        intro j
        have l : (s j).val < x.val := (lt_iff _ _).mp (fs_lt gx nx (q j))
        have d := q j
        rw [e] at d gx gz eq
        have u := step len gx d
        obtain ⟨y,r,t⟩ := (generated_iff _).mp (hit gz u)
        exact (ih (s j) l ⟨y,r⟩ t).trans (path_le w _ _ (by
          change Path (enc y) _;rw [t,eq]; exact .single ⟨by rw [Zeta.insert,raise,ds,raise,Expr.append_snoc];simp,j,u⟩))


theorem family_lift (pos : θ ≠ 0)
    (initial : ∀ z : BTBMS.Std, enc z.val = a → F.level θ 0 ≤ rk w z)
    (marker : ∀ u z : BTBMS.Std, a.columns <+: (enc u.val).columns → Solid (enc u.val) →
      enc z.val = mark (slot i) (enc u.val) → Ordinal.nfpFamily (F.lower θ) (Order.succ (rk w u)) ≤ rk w z) :
    Lift (F.level θ) w i a := by
  intro _ _;refine lift_of_marker (F.regular _) (next:=Ordinal.nfpFamily (F.lower θ)) ?_ ?_ initial marker
  · intro u v l
    exact Ordinal.nfpFamily_le_fp (fun j => (F.regular _).monotone) (l.trans (Ordinal.le_nfpFamily _ _))
      (fun j => (Ordinal.nfpFamily_fp (f:=F.lower θ) (i:=j) (F.regular _) _).le)
  intro x
  rw [F.above pos,Ordinal.derivFamily_succ]

theorem extend {f : Ordinal.{0} → Ordinal.{0}} (e : Lift f w i a) (p : a.columns <+: b.columns) :
    Lift f w i b := fun t => e (p.trans t)

theorem witness (e : Lift (F.level θ) w i a) (pre : a.columns <+: b.columns) (s : Solid b)
    (l : b.columns.length = k*2+(slot i+1)) (z : BTBMS.Std) (p : Path (Zeta.control i b) (enc z.val)) :
    ∃ t : BTBMS.Std, enc t.val = Zeta.control i b ∧ rk w t ≤ rk w z ∧ F.level θ (rk w t) = rk w t := by
  obtain ⟨v,g,h⟩ := (generated_iff _).mp (generated (generated_of_std z.property) p)
  exact ⟨⟨v,g⟩, h,path_le w _ _ (by change Path (enc v) _;rw [h];exact p), fixed (F.regular _) e pre s l _ h⟩

#print axioms family_lift
end R5Pos.Enum
