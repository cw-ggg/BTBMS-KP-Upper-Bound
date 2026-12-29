import R5IblpHit

/-! A finite existential block is coded by one family. No countability
    assumption on the Henkin model or choice scheme is used. -/
namespace R5IblpHit
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.RealClock
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} (B : Ground M)

theorem row_exists (F : M.F) (i : M.R) : ∃ G, ∀ y, M.upper y G ↔ B.edge F i y :=
  unary_family B.low (P:=B.edge F i) (fun y => B.edge_def (Term.const _) (Term.const _) y)

def row (F : M.F) (i : M.R) := (row_exists B F i).choose

theorem read (F : M.F) (i y : M.R) : M.upper y (row B F i) ↔ B.edge F i y :=
  (row_exists B F i).choose_spec y

theorem write {a b : M.R} (d : a ≠ b) (U V : M.F) :
    ∃ F, row B F a = U ∧ row B F b = V := by
  obtain ⟨F,h⟩ := binary_family B (E:=fun i y =>
    (i = a ∧ M.upper y U) ∨ (i = b ∧ M.upper y V)) fun i y =>
      ((Simple.eqR i (Term.const a)).and (Simple.elem y (Term.const U))).or
      ((Simple.eqR i (Term.const b)).and (Simple.elem y (Term.const V)))
  exact ⟨F,M.fam_ext (fun y => by rw [read,h];simp [d]),
    M.fam_ext (fun y => by rw [read,h];simp [Ne.symm d])⟩

def Readable (f : M.F → M.F) :=
  ∀ {X : Type} {Γ : Ctx M X} {F y}, Term Γ.fam F → Term Γ.real y →
    Simple Γ (fun x => M.upper (y x) (f (F x)))

def Test (Q : M.F → M.R → Prop) :=
  ∀ {X : Type} {Γ : Ctx M X} {F y}, Term Γ.fam F → Term Γ.real y →
    Simple Γ (fun x => Q (F x) (y x))

variable {B}

theorem Readable.slice {f : M.F → M.F} (r : Readable f) (B : Ground M) (i : M.R) :
    Readable (fun F => row B (f F) i) := by
  intro X Γ F y a b
  have p : Simple Γ (fun w => ∃ z, B.pair i (y w) = z ∧ M.upper z (f (F w))) := by
    refine exR ?_
    intro Y Δ π m z t
    exact (B.pair_def (Term.const _) (m.real b) t).and (r (m.fam a) t)
  exact p.congr fun _ => by simp [read,Ground.edge]

theorem read_id (M : Model) : Readable (M:=M) id := fun a b => Simple.elem b a

def Parameter (v : M.F → ℕ → M.F) :=
  ∀ f, Readable f → ∀ j, Readable (fun F => v (f F) j)

def vars (ρ : Env M) (v : M.F → ℕ → M.F) (A : M.F) (y : M.R) : Env M :=
  (Env.mk ρ.n ρ.r (v A)).bind .real y

def glue (B : Ground M) (a b : M.R) (U V : M.F) (y : M.R) :=
  ∃ i r, B.pair i r = y ∧ ((i=a ∧ M.upper r U) ∨ (i=b ∧ M.upper r V))

theorem glue_def (B : Ground M) (a b : M.R) (U V : M.F) : Unary (M:=M) (glue B a b U V) := by
  intro X Γ y e
  unfold glue
  refine exR ?_
  intro Y Δ π m i r
  refine exR ?_
  intro Z Θ σ n s q
  exact (B.pair_def (n.real r) q ((m.trans n).real e)).and
    (((Simple.eqR (n.real r) (Term.const _)).and (Simple.elem q (Term.const U))).or
      ((Simple.eqR (n.real r) (Term.const _)).and (Simple.elem q (Term.const V))))

def merge (B : Ground M) (a b : M.R) (U V : M.F) :=
  (unary_family B.low (glue_def B a b U V)).choose

theorem merged (B : Ground M) (a b : M.R) (U V : M.F) (y : M.R) :
    M.upper y (merge B a b U V) ↔ glue B a b U V y :=
  (unary_family B.low (glue_def B a b U V)).choose_spec _

theorem Readable.merge (B : Ground M) (a b : M.R) : ∀ f g, Readable f → Readable g → Readable (fun F => merge B a b (f F) (g F)) := by
  intro f g u z X Γ F y t e
  let S := fun i x y => B.pair i x = y
  have j : Simple Γ (fun x => ∃ i r, S i r (y x) ∧
      ((i=a ∧ M.upper r (f (F x))) ∨ (i=b ∧ M.upper r (g (F x))))) := by
    refine exR ?_
    intro Y Δ π m i r
    refine exR ?_
    intro Z Θ σ n s q
    exact (B.pair_def (n.real r) q ((m.trans n).real e)).and
      (((Simple.eqR (n.real r) (Term.const _)).and (u ((m.trans n).fam t) q)).or
        ((Simple.eqR (n.real r) (Term.const _)).and (z ((m.trans n).fam t) q)))
  exact j.congr fun _ => (merged B a b _ _ _).symm

theorem block (B : Ground M) {a b : M.R} (d : a ≠ b) (ρ : Env M) (p : Front)
    (l : p.level ≤ 1) (v : M.F → ℕ → M.F) (r : Parameter v) :
    ∃ Q : M.F → M.F → M.R → Prop, (∀ f g, Readable f → Readable g →
      Test (fun F y => Q (f F) (g F) y)) ∧
      ∀ A y, (¬p.eval (vars ρ v A y)) ↔ ∃ D, Q A D y := by
  induction p generalizing v with
  | leaf p =>
    refine ⟨fun A _ y => ¬p.eval (vars ρ v A y),?_,?_⟩
    · intro f g u _ X Γ F y t h
      apply Simple.neg
      apply LocalRead.evaluate
      refine ⟨fun _ => .const _,?_,?_⟩
      · rintro (_|i)
        · exact h
        exact .const _
      intro j Y Δ π m x e
      exact r f u j (m.fam t) e
    intro A y
    obtain ⟨z⟩ := M.fam
    exact ⟨fun h => ⟨z,h⟩,fun h => h.choose_spec⟩
  | bind c p ih =>
    rw [Front.level,Front.signs,first_cost] at l
    cases c with
    | false => simp at l
    | true =>
      have low : p.level ≤ 1 := by unfold Front.level;omega
      let w := fun F => cons (v (row B F a)) (row B F b)
      have k : Parameter w := by
        intro f t j
        cases j with
        | zero => exact t.slice B b
        | succ j => exact r (fun F => row B (f F) a) (t.slice B a) j
      obtain ⟨Q,t,h⟩ := ih low w k
      have proj (A G : M.F) : row B (merge B a b A G) a = A ∧ row B (merge B a b A G) b = G := by
        have r' (i y) : M.upper y (row B (merge B a b A G) i) ↔
            (i=a ∧ M.upper y A) ∨ (i=b ∧ M.upper y G) := by
          rw [read,Ground.edge,merged]
          constructor
          · rintro ⟨j,x,e,u⟩
            obtain ⟨rfl,rfl⟩ := B.pair_eq e
            exact u
          exact fun u => ⟨_,_,rfl,u⟩
        exact ⟨M.fam_ext (fun y => by rw [r'];simp [d]),
          M.fam_ext (fun y => by rw [r'];simp [Ne.symm d])⟩
      refine ⟨fun A D y => Q (merge B a b A (row B D a)) (row B D b) y,
        fun f g u z => t (fun F => merge B a b (f F) (row B (g F) a)) (fun F => row B (g F) b)
          (Readable.merge B a b f (fun F => row B (g F) a) u (z.slice B a)) (z.slice B b),?_⟩
      intro A y
      have h' (G : M.F) : (¬p.eval ((vars ρ v A y).top G)) ↔
          ∃ D, Q (merge B a b A G) D y := by
        have e : vars ρ w (merge B a b A G) y = (vars ρ v A y).top G := by
          simp only [vars,w,(proj A G).1,(proj A G).2];rfl
        rw [←e,h]
      change (¬∀ G, p.eval ((vars ρ v A y).top G)) ↔ _
      rw [not_forall]
      constructor
      · rintro ⟨G,g⟩
        obtain ⟨D,l'⟩ := (h' G).mp g
        obtain ⟨F,u,z⟩ := write B d G D
        exact ⟨F,by dsimp only;rw [u,z];exact l'⟩
      rintro ⟨F,u⟩
      exact ⟨_,(h' _).mpr ⟨_,u⟩⟩

#print axioms row_exists
#print axioms read
#print axioms write
#print axioms Readable.slice
#print axioms read_id
#print axioms glue_def
#print axioms merged
#print axioms Readable.merge
#print axioms block
end
end R5IblpHit
