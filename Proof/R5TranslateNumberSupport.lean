import R5TranslateNumberComp
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5TranslateNumber
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5TranslateVerified
open R5TranslateEnd (mark digits)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
  [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
  {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)
open OneY.PairPTO.ACA.Second
open R5TranslatePool (Diagram AtomRule)
open R5UpperChecker (checker)
open R5TranslateRows (Decoder)

/- 即使有一项不是标准数，也可直接对原模型中的有限骨架给证书。 -/
namespace Form
variable {R J} {P : Machine.Parts checker} {z y : N L} {F : R5UpperTruth.Frame L}

def Same (y : N L) (ρ τ : Env L) := (∀ i, ρ false i = τ false i) ∧
    ∀ i, i ≠ y → ρ true i = τ true i

theorem stable (p : Form) (s : Syntax R y (p.code.eval R z)) (u : ¬Free R true y (p.code.eval R z))
    {ρ τ : Env L} (h : Same y ρ τ) : p.eval R P z F ρ ↔ p.eval R P z F τ := by
  induction p generalizing ρ τ with
  | eqn => simp only [eval,h.1]
  | rel | flex => simp only [eval,h.1]
  | mem x j =>
    have a := s.root R
    simp [Inspect,code,T.mem,T.eval,R.left_pair,R.right_pair,(digits R).eq_iff] at a
    have n : j.eval R z ≠ y := fun e => u (a.2.mpr e.symm)
    simp only [eval,h.1,h.2 _ n]
  | nt p ih =>
    change Syntax R y (neg R (p.code.eval R z)) at s
    have t := s.root R
    simp [Inspect,neg,R.left_pair,R.right_pair,(digits R).eq_iff] at t
    exact not_congr (ih (s.child R t.1) (fun e => u (t.2.2.mpr e)) h)
  | con p q ih jh =>
    change Syntax R y (Con R (p.code.eval R z) (q.code.eval R z)) at s
    have t := s.root R
    simp [Inspect,Con,R.left_pair,R.right_pair,(digits R).eq_iff] at t
    exact and_congr (ih (s.child R t.1) (fun e => u (t.2.2.2.mpr (.inl e))) h)
      (jh (s.child R t.2.1) (fun e => u (t.2.2.2.mpr (.inr e))) h)
  | ex k x p ih =>
    rw [eval,eval]
    refine exists_congr fun t => and_congr_right fun _ => ?_
    have same : Same y (push ρ k (x.eval R z) t) (push τ k (x.eval R z) t) := by
      constructor
      · intro i; simp only [push,h.1]
      intro i a; simp only [push,h.2 i a]
    cases k
    · change Syntax R y (R5UpperTranslation.ex R 5 (x.eval R z) (p.code.eval R z)) at s
      have g := s.root R
      simp [Inspect,R5UpperTranslation.ex,R.left_pair,R.right_pair,(digits R).eq_iff] at g
      exact ih (s.child R g.1) (fun e => u (g.2.2.mpr e)) same
    by_cases v : y = x.eval R z
    · have eq : push ρ true (x.eval R z) t = push τ true (x.eval R z) t := by
        funext k j
        cases k
        · exact same.1 j
        by_cases r : j=y
        · simp [push,r,v]
        exact same.2 j r
      rw [eq]
    change Syntax R y (R5UpperTranslation.ex R 6 (x.eval R z) (p.code.eval R z)) at s
    have g := s.root R
    simp [Inspect,R5UpperTranslation.ex,R.left_pair,R.right_pair,(digits R).eq_iff] at g
    exact ih (s.child R g.1) (fun e => u (g.2.2.mpr ⟨v,e⟩)) same
end Form

variable {R J} {P : Machine.Parts checker} {A : AtomRule (inL V)} {Q : Diagram R A} {Y : Obj V}
  {y p : N L}

def MatrixRead (J : F.Context G) (Q : Diagram R A) (y p : N L) :=
  ∃ a, Reads J Q p a ∧ Independent y a

theorem supported (D : Decoder R Q.d Y Q.I) (t : Tags R J A) (m : Matrix R y p)
    (z : N L) (b : Form) (u : b.Uses R z (Form.Atom R J A P))
    (h : p = b.code.eval R z) : MatrixRead J Q y p := by
  subst p
  refine ⟨_,Form.read D t b u,?_⟩
  intro ρ x Z W v
  apply Form.stable _ m.2.2.1 m.2.1
  constructor
  · intro i; simp [push]
  intro i n; simp [push,n]
end
end R5TranslateNumber
