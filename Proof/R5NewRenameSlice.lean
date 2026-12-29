import R5NewClockAtoms

/-! 按原始改名检查器的 Use 和 Live 分离内部归纳谓词。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof.Renaming
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation R5TranslateLogic Pool
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {D : Basis M} [OrderedBasis D] {W : Scope D} (A : Frame W)
    {B F : Bool → Obj D} {g z w : Obj D} {X : Type} {τ : Input D X}

abbrev Four := ∀ {N : Type} [LinearOrder N] [Zero N] {T : ℕ → N → N → Prop},
  RawModel T → N → N → N → N → Prop

def coded (Q : Four) (a b c d : Obj D) := ∃ i j k l,
  a = natObj D i ∧ b = natObj D j ∧ c = natObj D k ∧ d = natObj D l ∧ Q R i j k l

theorem coded_iff (Q : Four) (i j k l : M.N) :
    coded R Q (natObj D i) (natObj D j) (natObj D k) (natObj D l) ↔ Q R i j k l := by
  simp [coded,(nat_inj D).eq_iff]

include A in
theorem coded_plain (Q : Four) (q : Raw.PRPred (fun r z => Q r (r.left (r.left z))
      (r.right (r.left z)) (r.left (r.right z)) (r.right (r.right z))))
    {a b c d : X → Obj D} (u : Mark W τ a) (v : Mark W τ b) (t : Mark W τ c) (s : Mark W τ d) :
    Plain W τ (fun x => coded R Q (a x) (b x) (c x) (d x)) := by
  obtain ⟨f,_,run⟩ := q
  let P := fun x => ∃ z, Here z ∧ A.rel (Raw.runIndex f) z (natObj D R.one) ∧
    unpack A z fun i j => (unpack A i fun r s => a x = r ∧ b x = s) ∧
      (unpack A j fun r s => c x = r ∧ d x = s)
  have h : Plain W τ P := by
    refine Plain.existsPart false (Mark.const A.nums.omega) ?_
    intro Y υ π m z e
    refine (A.test _ e (Mark.const (Scope.down A.nums.omega (nat_mem D R.one)))).and
      (unpack_plain A e ?_)
    intro Z κ σ n i j p r
    let o := m.trans n
    refine (unpack_plain A p ?_).and (unpack_plain A r ?_)
    · intro T η δ l _ _ f g
      exact (Plain.eq ((o.trans l).pull u) f).and (Plain.eq ((o.trans l).pull v) g)
    intro T η δ l _ _ f g
    exact (Plain.eq ((o.trans l).pull t) f).and (Plain.eq ((o.trans l).pull s) g)
  refine h.congr ?_
  intro x
  constructor
  · rintro ⟨y,h,r,e⟩
    obtain ⟨y,rfl⟩ := (numbers _).mp h
    rw [A.values,R.graph,run] at r
    rw [← R.pair_unpair y,unpack_pair R A] at e
    rw [← R.pair_unpair (R.left y),← R.pair_unpair (R.right y),unpack_pair R A,unpack_pair R A] at e
    exact ⟨_,_,_,_,e.1.1,e.1.2,e.2.1,e.2.2,r⟩
  rintro ⟨i,j,k,l,e₁,e₂,e₃,e₄,r⟩
  refine ⟨_,nat_mem D (R.pair (R.pair i j) (R.pair k l)),?_,?_⟩
  · simpa only [A.values,R.graph,run,R.left_pair,R.right_pair] using r
  rw [unpack_pair R A,unpack_pair R A,unpack_pair R A]
  exact ⟨⟨e₁,e₂⟩,e₃,e₄⟩

def Same (B F : Bool → Obj D) (z w : Obj D) (b : Bool) (i j : M.N) :=
  ∀ v, mem v (B b) → (look F b z (natObj D i) v ↔ look F b w (natObj D j) v)

def Agree (B F : Bool → Obj D) (e p : M.N) (z w : Obj D) :=
  ∀ b i j, Use R b e p i j → Same B F z w b i j

def matchesAt (B F : Bool → Obj D) (e p z w : Obj D) (b : Bool) :=
  ∀ i, Here i → ∀ j, Here j → coded R (fun r => Use r b) e p i j →
    ∀ v, mem v (B b) → (look F b z i v ↔ look F b w j v)

include A in
theorem matches_plain (P : Pool W B F) {e p z w : X → Obj D}
    (u : Mark W τ e) (v : Mark W τ p) (a : Mark W τ z) (c : Mark W τ w) (b : Bool) :
    Plain W τ (fun x => matchesAt R B F (e x) (p x) (z x) (w x) b) := by
  refine Plain.forallPart false (Mark.const A.nums.omega) ?_
  intro Y υ π m i h
  refine Plain.forallPart false (Mark.const A.nums.omega) ?_
  intro Z κ σ n j k
  let o := m.trans n
  have d := Raw.PR.id.left
  have f := Raw.PR.id.right
  refine (coded_plain R A (fun r => Use r b) (pr_use b d.left d.right f.left f.right)
    (o.pull u) (o.pull v) (n.pull h) k).imp (Plain.forallPart false (Mark.const (P.base b)) ?_)
  intro T η δ l _ t
  exact (P.plain b ((o.trans l).pull a) ((n.trans l).pull h) t).iff
    (P.plain b ((o.trans l).pull c) (l.pull k) t)

theorem matches_iff (e p : M.N) :
    (matchesAt R B F (natObj D e) (natObj D p) z w false ∧
     matchesAt R B F (natObj D e) (natObj D p) z w true) ↔ Agree R B F e p z w := by
  constructor
  · intro q b i j h
    have a : matchesAt R B F (natObj D e) (natObj D p) z w b := by
      cases b; exact q.1; exact q.2
    exact a _ (nat_mem D i) _ (nat_mem D j) ((coded_iff R _ _ _ _ _).mpr h)
  intro q
  have a (b) : matchesAt R B F (natObj D e) (natObj D p) z w b := by
    intro x u y v h
    obtain ⟨x,rfl⟩ := (numbers _).mp u
    obtain ⟨y,rfl⟩ := (numbers _).mp v
    exact q b x y ((coded_iff R _ _ _ _ _).mp h)
  exact ⟨a false,a true⟩

def Good (B F : Bool → Obj D) (g : Obj D) (l n p : M.N) :=
  p < n → IsCode R p → ∀ e, Live R l e p → ∀ z, mem z (domain F) → ∀ w, mem w (domain F) →
    Agree R B F e p z w → (Sat D g p z ↔ Sat D g (target R e) w)

def guard : Four := fun r l n p e => p < n ∧ IsCode r p ∧ Live r l e p

include A in
theorem good_slice (P : Pool W B F) (wg : W.has g) (l n : M.N) :
    Slice W (omegaObj D) (fun x => ∃ p, x = natObj D p ∧ Good R B F g l n p) := by
  let Q := fun p => ∀ e, Here e → coded R guard (natObj D l) (natObj D n) p e →
    unpack A e fun _ r => unpack A r fun _ q =>
      ∀ z, mem z (domain F) → ∀ w, mem w (domain F) →
      (matchesAt R B F e p z w false ∧ matchesAt R B F e p z w true) → (bit g p z ↔ bit g q w)
  have h : Plain W (OneArg D) Q := by
    refine Plain.forallPart false (Mark.const A.nums.omega) ?_
    intro X τ π m e u
    have a := Raw.PR.id.left
    have b := Raw.PR.id.right
    have d := (b.left.lt a.right).and ((pr_codeTest b.left).and (pr_live a.left b.right b.left))
    refine (coded_plain R A guard d (Mark.const (Scope.down A.nums.omega (nat_mem D l)))
      (Mark.const (Scope.down A.nums.omega (nat_mem D n))) (m.pull (Mark.id W)) u).imp
      (unpack_plain A u ?_)
    intro Y υ σ k _ _ _ r
    refine unpack_plain A r ?_
    intro Z κ ρ s _ _ _ q
    refine Plain.forallPart false (Mark.const P.has) ?_
    intro T η δ t _ z
    refine Plain.forallPart false (Mark.const P.has) ?_
    intro U ξ θ j _ w
    let o := t.trans j
    let i := k.trans (s.trans o)
    let p := (m.trans i).pull (Mark.id W)
    have a := matches_plain R A P (i.pull u) p (j.pull z) w
    exact ((a false).and (a true)).imp ((bit_plain (Mark.const wg) p (j.pull z)).iff
      (bit_plain (Mark.const wg) (o.pull q) w))
  refine (h.fast.sep A.nums.omega).congr ?_
  intro x m
  obtain ⟨p,rfl⟩ := (numbers _).mp m
  have u (e : M.N) (T : Obj D → Prop) :
      unpack A (natObj D e) (fun _ r => unpack A r (fun _ q => T q)) ↔ T (natObj D (target R e)) := by
    conv_lhs => rw [← R.pair_unpair e,unpack_pair R A,← R.pair_unpair (R.right e),unpack_pair R A]
    rfl
  constructor
  · intro a
    refine ⟨p,rfl,?_⟩
    intro b c e d z y w v i
    have j := a _ (nat_mem D e) ((coded_iff R _ _ _ _ _).mpr ⟨b,c,d⟩)
    rw [u] at j
    exact j _ y _ v ((matches_iff R _ _).mpr i)
  rintro ⟨p',r,b⟩ e m t
  obtain rfl := nat_inj D r
  obtain ⟨e,rfl⟩ := (numbers _).mp m
  obtain ⟨f,c,d⟩ := (coded_iff R _ _ _ _ _).mp t
  rw [u]
  intro z y w v i
  exact b f c e d z y w v ((matches_iff R _ _).mp i)

end R5NewClock.Proof.Renaming
