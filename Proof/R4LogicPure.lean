import R4LogicSource

/-! Syntactic elimination of the unused sort and of all relation symbols
other than membership. In particular the use of Henkin completeness in
`guarded_proof` does not require any set rule in the resulting proof. -/
namespace R4Logic.PureProof
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Formula Function

variable {p q : Formula} {f g : ℕ → ℕ} {Γ : Set Formula}

/-- A syntactic projection. This need only preserve derivations with
pure assumptions, not truth under arbitrary second-sort interpretations. -/
def project : Formula → Formula
  | .eq x y => .eq x y
  | .rel 0 x y => bel x y
  | .rel (_+1) x y => .eq x y
  | .mem x _ => .eq x x
  | .neg a => .neg (project a)
  | .and a b => .and (project a) (project b)
  | .ex x a => .ex x (project a)
  | .exSet _ a => project a

theorem pure (p : Formula) : Matrix false (project p) := by
  induction p with
  | eq | mem => exact .eq _ _
  | rel r => cases r; exact .mem _ _; exact .eq _ _
  | neg _ h => exact .neg h
  | and _ _ h k => exact .both h k
  | ex _ _ h => exact .exists' _ rfl h
  | exSet _ _ h => exact h

theorem fixed {s : Bool} (h : Matrix s p) : project p = p := by
  induction h <;> simp_all [project,bounded,bel]

theorem free_iff (p : Formula) (i : ℕ) : (project p).free false i ↔ p.free false i := by
  induction p with
  | rel r => cases r <;> simp [project,bel,free]
  | _ => simp_all [project,free]

theorem rename (r : Ren f g p q) : Ren f id (project p) (project q) := by
  induction r with
  | eq | mem => exact .eq
  | @rel _ _ r _ _ => cases r <;> first | exact .rel | exact .eq
  | neg _ h => exact .neg h
  | and _ _ h k => exact .and h k
  | ex fresh _ h => exact .ex (fun i t => fresh i ((free_iff _ _).mp t)) h
  | exSet _ _ h => exact h

theorem image (r : Ren f g p q) (j : ℕ) (v : q.free false j) :
    ∃ i, p.free false i ∧ f i = j := by
  induction r generalizing j with
  | @eq _ _ x y | @rel _ _ _ x y =>
    rcases v with ⟨_,rfl|rfl⟩
    · exact ⟨x,⟨rfl,.inl rfl⟩,rfl⟩
    exact ⟨y,⟨rfl,.inr rfl⟩,rfl⟩
  | @mem _ _ x _ => exact ⟨x,rfl,Eq.symm v⟩
  | neg _ h => exact h _ v
  | and _ _ h k =>
    rcases v with a|b
    · obtain ⟨i,t,s⟩ := h _ a
      exact ⟨i,.inl t,s⟩
    obtain ⟨i,t,s⟩ := k _ b
    exact ⟨i,.inr t,s⟩
  | @ex _ _ _ _ x y _ _ h =>
    obtain ⟨i,t,s⟩ := h _ v.2
    have a : i ≠ x := by
      rintro rfl
      exact v.1 rfl (s.symm.trans (update_self _ _ _))
    exact ⟨i,⟨fun _ => a,t⟩,(update_of_ne a _ _).symm.trans s⟩
  | exSet _ _ h =>
    obtain ⟨i,t,s⟩ := h _ v.2
    exact ⟨i,⟨by simp,t⟩,s⟩

/-- Invert a renaming only on the free support. The inverse map must be
updated with the new binder before descending into its body. -/
theorem reverse (r : Ren f g p q) (d : ℕ → ℕ) (inv : ∀ i, p.free false i → d (f i) = i) :
    Ren d id (project q) (project p) := by
  induction r generalizing d with
  | @eq f g x y =>
    have h : Ren d id (.eq (f x) (f y)) (.eq (d (f x)) (d (f y))) := .eq
    rw [inv x ⟨rfl,.inl rfl⟩,inv y ⟨rfl,.inr rfl⟩] at h
    exact h
  | @rel f g r x y =>
    have h : Ren d id (project (.rel r (f x) (f y))) (project (.rel r (d (f x)) (d (f y)))) := by
      cases r <;> first | exact .rel | exact .eq
    rw [inv x ⟨rfl,.inl rfl⟩,inv y ⟨rfl,.inr rfl⟩] at h
    exact h
  | @mem f g x _ =>
    have h : Ren d id (.eq (f x) (f x)) (.eq (d (f x)) (d (f x))) := .eq
    rw [inv x rfl] at h
    exact h
  | neg _ h => exact .neg (h d inv)
  | and _ _ h k => exact .and (h d fun i t => inv i (.inl t)) (k d fun i t => inv i (.inr t))
  | @ex f g p q x y fresh sub h =>
    apply Ren.ex
    · intro j v ne
      obtain ⟨i,t,rfl⟩ := image sub j ((free_iff _ _).mp v)
      have a : i ≠ x := by rintro rfl; exact ne (update_self _ _ _)
      rw [update_of_ne a,inv i ⟨fun _ => a,t⟩]
      exact a
    apply h
    intro i t
    by_cases a : i = x
    · subst i; simp
    rw [update_of_ne a,update_of_ne (fresh i t a)]
    exact inv i ⟨fun _ => a,t⟩
  | exSet _ _ h => exact h d fun i t => inv i ⟨by simp,t⟩

theorem eval (p : Formula) (v : Formula → Bool) :
    (project p).boolEval v = p.boolEval (fun q => (project q).boolEval v) := by
  induction p with
  | neg _ h => exact congrArg Bool.not h
  | and _ _ h k => simp only [project,boolEval,h,k]
  | _ => rfl

/-- The original rules with a syntactic check on every conclusion and
premise. Neither sort markers nor second-sort variables can occur. -/
def calculus : Calculus Formula :=
  { Readback.thin ∅ with
    rule := fun n s p =>
      Second.Rule n s p ∧ Matrix false p ∧ ∀ i, Matrix false (s i) }

abbrev Proves := Derives calculus

theorem logical (h : Logical p) (m : Matrix false p) : Proves Γ p := by
  exact .rule (n := 0) (p := Fin.elim0) ⟨.logical h,m,fun i => i.elim0⟩ (fun i => i.elim0)

theorem mp (a : Proves Γ p) (c : Proves Γ (p.imp q))
    (m : Matrix false p) (t : Matrix false q) : Proves Γ q := by
  refine .rule (n := 2) (p := ![p,p.imp q]) ⟨.mp rfl,t,?_⟩ ?_
  · intro i; fin_cases i
    · exact m
    exact Val.imp_matrix m t
  intro i; fin_cases i
  · exact a
  exact c

theorem alpha (m : Matrix false p) (t : Matrix false q) (r : Ren id id p q) :
    Proves Γ (p.imp q) := by
  have s : Ren (update id 0 0) id p q := by
    rw [show update (id : ℕ → ℕ) 0 0 = id from update_eq_self _ _]; exact r
  exact mp (logical (.refl 0) (.eq _ _))
    (logical (.replace s) (Val.imp_matrix (.eq _ _) (Val.imp_matrix m t)))
    (.eq _ _) (Val.imp_matrix m t)

theorem double_neg (m : Matrix false p) (h : Proves Γ p) : Proves Γ p.neg.neg := by
  have t : (p.imp p.neg.neg).taut := by
    apply (taut_iff _).mpr
    intro v
    simp only [Formula.imp,boolEval]; cases p.boolEval v <;> rfl
  exact mp h (logical (.taut t) (Val.imp_matrix m (.neg (.neg m)))) m (.neg (.neg m))

theorem project_logical (h : Logical p) : Proves Γ (project p) := by
  have m := pure p
  cases h with
  | taut h =>
    refine logical (.taut ((taut_iff _).mpr fun v => ?_)) m
    rw [eval]
    exact (taut_iff _).mp h _
  | refl => exact logical (.refl _) m
  | replace r => exact logical (.replace (rename r)) m
  | introNum r => exact logical (.introNum (rename r)) m
  | spec r => exact logical (.spec (rename r)) m
  | introSet r => exact alpha (pure _) (pure _) (reverse r id (fun _ _ => rfl))
  | @specSet _ _ p q r =>
    have t : (((project p).imp (project q)).imp ((project p).neg.neg.imp (project q))).taut := by
      apply (taut_iff _).mpr
      intro v
      simp only [Formula.imp,boolEval]
      cases (project p).boolEval v <;> cases (project q).boolEval v <;> rfl
    have a := Val.imp_matrix (pure p) (pure q)
    exact mp (alpha (pure p) (pure q) (rename r))
      (logical (.taut t) (Val.imp_matrix a m)) a m

theorem project_rule {n : ℕ} {s : Fin n → Formula} (r : Second.Rule n s p)
    (ih : ∀ i, Proves Γ (project (s i))) : Proves Γ (project p) := by
  have m := pure p
  cases r with
  | logical h => exact project_logical h
  | mp h =>
    have t := ih 1
    rw [h] at t
    exact mp (ih 0) t (pure _) m
  | gen x => exact .rule (n := 1) (p := project ∘ _) ⟨.gen x,m,fun _ => pure _⟩ ih
  | genSet => exact double_neg (pure _) (ih 0)
  | elim h fresh =>
    refine .rule (n := 1) (p := project ∘ _) ⟨.elim ?_ ?_,m,fun _ => pure _⟩ ih
    · simp only [comp_apply,h]; rfl
    exact fun e => fresh ((free_iff _ _).mp e)
  | elimSet h _ =>
    have t := ih 0
    rw [h] at t
    exact t

theorem project_proof (base : ∀ q ∈ Γ, Matrix false q)
    (h : Derives (Readback.thin ∅) Γ p) : Proves Γ (project p) := by
  induction h with
  | base t => exact (Set.notMem_empty _ t).elim
  | hyp t => rw [fixed (base _ t)]; exact .hyp t
  | rule r _ ih => exact project_rule r ih

theorem finite (base : ∀ q ∈ Γ, Matrix false q) (m : Matrix false p)
    (h : Derives (Readback.thin ∅) Γ p) : ∃ F : Set Formula,
    F.Finite ∧ F ⊆ Γ ∧ (∀ q ∈ F, Matrix false q) ∧ Proves F p := by
  have d := project_proof base h
  rw [fixed m] at d
  obtain ⟨F,a,b,c⟩ := d.support
  exact ⟨F,a,b,fun _ e => base _ (b e),c⟩

open HeadBackground (weaken)
open Val (all_matrix imp_matrix alt_matrix)

theorem base_pure (h : Source.Base p) : Matrix false p := by
  cases h with
  | ext => exact weaken Small.extension.mat
  | pair => exact .exists' _ rfl (weaken Small.pairing.mat)
  | union => exact .exists' _ rfl (weaken Small.union.mat)
  | separate m _ => exact .exists' _ rfl (weaken (Source.sep_small m))
  | collect m _ =>
    exact imp_matrix (all_matrix _ (imp_matrix (.mem _ _) (.exists' _ rfl (weaken m))))
      (.exists' _ rfl (all_matrix _ (imp_matrix (.mem _ _) (.bd _ _ (by decide) (weaken m)))))
  | induction m _ =>
    exact imp_matrix (all_matrix _ (imp_matrix (all_matrix _ (imp_matrix (.mem _ _) m))
      (.exists' _ rfl (.both (.eq _ _) m)))) (all_matrix _ m)

variable (Q : Declared.Order)

theorem guarded_pure : Matrix false (Source.guarded Q) :=
  imp_matrix (weaken Small.good.mat) (alt_matrix (.exists' _ rfl (weaken Small.surjection.mat))
    (.exists' _ rfl (weaken (bounded_matrix Q))))

theorem distinguished_pure : Matrix false Source.distinguished :=
  .exists' _ rfl (.exists' _ rfl (.both (weaken Small.good.mat)
    (.neg (.exists' _ rfl (weaken Small.surjection.mat)))))

/-- Only basic bounded matrices, one-existential bounded witness axioms,
bounded collection and full pure induction remain as assumptions. -/
theorem guarded (pr : Bare.proves Schema.KNamed Q) :
    ∃ F : Set Formula, F.Finite ∧ F ⊆ Source.theory ∧ (∀ q ∈ F, Matrix false q) ∧
      Proves F (Source.guarded Q) :=
  finite (fun _ h => base_pure h) (guarded_pure Q) (Source.guarded_proof Q pr)

theorem closed (pr : Bare.proves Schema.KNamed Q) :
    ∃ F : Set Formula, F.Finite ∧ F ⊆ insert Source.distinguished Source.theory ∧
      (∀ q ∈ F, Matrix false q) ∧ Proves F (sentence Q) := by
  refine finite ?_ (.exists' _ rfl (weaken (bounded_matrix Q))) (Source.source_proof Q pr)
  rintro q (rfl|m)
  · exact distinguished_pure
  exact base_pure m

#print axioms project_proof
#print axioms guarded
#print axioms closed
end R4Logic.PureProof
