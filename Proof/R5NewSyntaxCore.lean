import R5NewLogicSearch

set_option autoImplicit false
namespace R5NewSyntax

structure Model where
  U : Type
  fn : ℕ → U → U → U → U → U → U
  pred : ℕ → U → U → U → U → U → Prop

inductive Term where
  | var (i : ℕ)
  | app (k : ℕ) (a b c d e : Term)

inductive Sentence where
  | eq (a b : Term)
  | pred (k : ℕ) (a b c d e : Term)
  | and (p q : Sentence)
  | neg (p : Sentence)
  | all (p : Sentence)

abbrev Theory := ℕ → Sentence



def Term.eval (M : Model) (x : M.U) (v : List M.U) : Term → M.U
  | .var i => v.getD i x
  | .app k a b c d e => M.fn k (Term.eval M x v a) (Term.eval M x v b) (Term.eval M x v c) (Term.eval M x v d) (Term.eval M x v e)

def Sentence.holds (M : Model) (x : M.U) (v : List M.U) : Sentence → Prop
  | .eq a b => a.eval M x v = b.eval M x v
  | .pred k a b c d e => M.pred k (a.eval M x v) (b.eval M x v) (c.eval M x v)
      (d.eval M x v) (e.eval M x v)
  | .and p q => Sentence.holds M x v p ∧ Sentence.holds M x v q
  | .neg p => ¬ Sentence.holds M x v p
  | .all p => ∀ z, Sentence.holds M x (z :: v) p

end R5NewSyntax
