import R5NewClockEnv

/-! 原七标签语法的三种原子。个体关系和二阶隶属分别由给定的集合图解释。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation
open Pool
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {B F : Bool → Obj D} {z y : Obj D} {X : Type} {τ : Input D X}
    {f g h : X → Obj D}

def applyAt (B F : Bool → Obj D) (b : Bool) (z i j : Obj D) (Q : Obj D → Obj D → Prop) :=
  ∃ u, mem u (B false) ∧ look F false z i u ∧
    ∃ v, mem v (B b) ∧ look F b z j v ∧ Q u v

theorem apply_plain {Q : X → Obj D → Obj D → Prop} (P : Pool W B F) (b : Bool)
    (z : Mark W τ f) (i : Mark W τ g) (j : Mark W τ h) (q : Atomic W τ Q) :
    Plain W τ (fun x => applyAt B F b (f x) (g x) (h x) (Q x)) := by
  refine Plain.existsPart false (Mark.const (P.base false)) ?_
  intro Y υ π m u r
  refine (P.plain false (m.pull z) (m.pull i) r).and (Plain.existsPart false (Mark.const (P.base b)) ?_)
  intro Z κ σ n v t
  let a := m.trans n
  exact (P.plain b (a.pull z) (a.pull j) t).and (q a (n.pull r) t)

theorem apply_iff (P : Pool W B F) {b : Bool} {i j u v : Obj D} {Q : Obj D → Obj D → Prop}
    (m : mem z (domain F)) (p : mem u (B false)) (q : mem v (B b))
    (l : look F false z i u) (k : look F b z j v) :
    applyAt B F b z i j Q ↔ Q u v := by
  refine ⟨?_,fun w => ⟨_,p,l,_,q,k,w⟩⟩
  rintro ⟨r,_,s,t,_,h,e⟩
  exact P.unique m s l ▸ P.unique m h k ▸ e

variable [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred) (A : Frame W)
    {V : Obj D → Obj D → Obj D → Prop} {L : Obj D → Obj D → Prop}

def atoms (B F : Bool → Obj D) (V : Obj D → Obj D → Obj D → Prop)
    (L : Obj D → Obj D → Prop) (p z : Obj D) := unpack A p fun t r =>
  unpack A r fun i j =>
    (t = natObj D (num R 0) ∧ applyAt B F false z i j Eq) ∨
    (t = natObj D (num R 1) ∧ unpack A j (fun k l => applyAt B F false z k l (V i))) ∨
    (t = natObj D (num R 2) ∧ applyAt B F true z i j L)

theorem atoms_plain (P : Pool W B F) (v : LocalRow W V) (l : LocalRelation W L) :
    LocalRelation W (atoms R A B F V L) := by
  intro X τ p z d e
  refine unpack_plain A d ?_
  intro Y υ π m t r a b
  refine unpack_plain A b ?_
  intro Z κ σ n i j h k
  let u := (m.trans n).pull e
  have s (q) := Plain.eq (n.pull a) (Mark.const (Scope.down A.nums.omega (nat_mem D (num R q))))
  refine ((s 0).and (apply_plain P false u h k ?_)).or
    (((s 1).and (unpack_plain A k ?_)).or ((s 2).and (apply_plain P true u h k ?_)))
  · exact fun _ _ _ _ _ _ x y => Plain.eq x y
  · intro T η γ r c f x y
    exact apply_plain P false (r.pull u) x y (fun _ _ _ o _ _ a b => v (o.pull (r.pull h)) a b)
  exact fun _ _ _ _ _ _ x y => l x y

abbrev eqCode (i j : M.N) := R.pair (num R 0) (R.pair i j)
abbrev relCode (k i j : M.N) := R.pair (num R 1) (R.pair k (R.pair i j))
abbrev memCode (i j : M.N) := R.pair (num R 2) (R.pair i j)

theorem numeral_inj : Function.Injective (num R) := by
  apply StrictMono.injective
  apply strictMono_nat_of_lt_succ
  intro i
  rw [R5UpperTranslation.num,R.s]
  exact R.M.lt_next _

theorem numeral_eq {i j : ℕ} : natObj D (num R i) = natObj D (num R j) ↔ i=j :=
  (nat_inj D).eq_iff.trans (numeral_inj R).eq_iff

theorem atom_eq (i j : M.N) : atoms R A B F V L (natObj D (eqCode R i j)) z ↔
    applyAt B F false z (natObj D i) (natObj D j) Eq := by
  simp [atoms,eqCode,unpack_pair R A,numeral_eq R]

theorem atom_rel (k i j : M.N) : atoms R A B F V L (natObj D (relCode R k i j)) z ↔
    applyAt B F false z (natObj D i) (natObj D j) (V (natObj D k)) := by
  simp [atoms,relCode,unpack_pair R A,numeral_eq R]

theorem atom_mem (i j : M.N) : atoms R A B F V L (natObj D (memCode R i j)) z ↔
    applyAt B F true z (natObj D i) (natObj D j) L := by
  simp [atoms,memCode,unpack_pair R A,numeral_eq R]

omit [LinearOrder M.N] [Zero M.N] in
theorem apply_same {b c : Bool} {x i j : M.N} {Q : Obj D → Obj D → Prop}
    (u : updates (change B F) b x z y) (p : ¬(b=false ∧ x=i)) (q : ¬(b=c ∧ x=j)) :
    applyAt B F c z (natObj D i) (natObj D j) Q ↔ applyAt B F c y (natObj D i) (natObj D j) Q := by
  have k {w r} (m : ¬(b=w ∧ x=r)) :=
    u w (natObj D r) (nat_mem D r) (fun ⟨h,e⟩ => m ⟨h,nat_inj D e⟩)
  exact exists_congr fun a => and_congr_right fun d => and_congr (k p a d)
    (exists_congr fun a => and_congr_right fun d => and_congr (k q a d) Iff.rfl)

theorem atom_agree : AtomicAgree R (domain F) (atoms R A B F V L) (change B F) := by
  rintro b x p y w ⟨j,l,h⟩ u v _ _ k
  have first (i : ℕ) (e : R.left p = num R i) : j=i := (numeral_inj R) (h.symm.trans e)
  have one (i) (a : R.left p = num R i) : p = R.pair (num R i)
      (R.pair (R.left (R.right p)) (R.right (R.right p))) := by
    rw [R.pair_unpair,← a,R.pair_unpair]
  rcases u.root R with ⟨e,n,_⟩|⟨e,n,_⟩|⟨e,n,s⟩|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩
  · rw [one 0 e,atom_eq R A,atom_eq R A]
    exact apply_same k (by cases b <;> simp; tauto) (by cases b <;> simp; tauto)
  · have t : p = relCode R (R.left (R.right p)) (R.left (R.right (R.right p)))
        (R.right (R.right (R.right p))) := by
      rw [relCode,R.pair_unpair]; exact one _ e
    rw [t,atom_rel R A,atom_rel R A]
    exact apply_same k (by cases b <;> simp; tauto) (by cases b <;> simp; tauto)
  · rw [one 2 e,atom_mem R A,atom_mem R A]
    exact apply_same k (by cases b <;> simp; tauto) (by cases b <;> simp; tauto)
  all_goals have a := first _ e; omega

end R5NewClock.Proof
