import R5TRPropagatePrice

/-! The old cuts from the right cut for one empty key to R₁. At n,
first take the right cut for n+1 and then the left cut for n+2. -/
set_option autoImplicit false
namespace R5TRPropagate
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local R5TRClock R5AdmissibleDomain
open OneY.PairPTO.ACA (lessIndex)
noncomputable section
variable {M : Model} (G : Ground M)

def old := sum G (product G (numbers G) (sides G)) (point G)
def side (b : Bool) := G.pair (G.numeral (if b then G.one else G.zero)) (G.numeral G.zero)
def event (n : M.N) (b : Bool) := G.pair (G.numeral G.zero) (G.pair (G.numeral n) (side G b))
def last := G.pair (G.numeral G.one) (G.numeral G.zero)

theorem paid (w : HasW G) : Paid (old G) := sumPaid G _ _ (productPaid G _ _ w
  (numbersPaid G) (sumPaid G _ _ (pointPaid G) (pointPaid G))) (pointPaid G)

theorem here (n : M.N) (b : Bool) : (old G).has (event G n b) := by
  refine .inl ⟨_,⟨_,_,rfl,⟨n,rfl⟩,?_⟩,rfl⟩
  cases b
  · exact .inl ⟨_,rfl,rfl⟩
  exact .inr ⟨_,rfl,rfl⟩

theorem endHere : (old G).has (last G) := .inr ⟨_,rfl,rfl⟩

theorem view {s : M.R} (h : (old G).has s) : s = last G ∨ ∃ n b, s = event G n b := by
  rcases h with ⟨_,⟨x,y,rfl,⟨n,rfl⟩,a⟩,rfl⟩|⟨_,e,rfl⟩
  · rcases a with ⟨_,e,rfl⟩|⟨_,e,rfl⟩
    · rw [show _ = G.numeral G.zero from e]; exact .inr ⟨n,false,rfl⟩
    rw [show _ = G.numeral G.zero from e]; exact .inr ⟨n,true,rfl⟩
  rw [show _ = G.numeral G.zero from e]; exact .inl rfl

theorem prior (n : M.N) (b : Bool) : (old G).lt (event G n b) (last G) := by
  refine .inl ⟨?_,.inl ⟨_,rfl,rfl⟩⟩
  exact (here G n b).resolve_right (by
    rintro ⟨_,_,e⟩; exact G.ar.succ_ne _ (G.numeral_inj (G.pair_eq e).1))

theorem seqLt {i j : M.N} {a b : Bool} (h : M.pred lessIndex i j ∨ i = j ∧ a = false ∧ b = true) :
    (old G).lt (event G i a) (event G j b) := by
  refine .inl ⟨(prior G i a).resolve_right (by
    rintro ⟨⟨_,_,e⟩,_⟩; exact G.ar.succ_ne _ (G.numeral_inj (G.pair_eq e).1)) |>.1,
    .inr ⟨_,_,?_,rfl,rfl⟩⟩
  refine ⟨_,_,_,_,rfl,rfl,?_⟩
  rcases h with l | ⟨rfl,rfl,rfl⟩
  · exact .inl ⟨i,j,rfl,rfl,l⟩
  exact .inr ⟨rfl,.inl ⟨⟨_,rfl,rfl⟩,.inl ⟨_,rfl,rfl⟩⟩⟩

theorem increasing (d : Paid (old G)) {i j : M.N} {a b : Bool}
    (l : (old G).lt (event G i a) (event G j b)) :
    M.pred lessIndex i j ∨ i = j ∧ a = false ∧ b = true := by
  have no (r : (old G).lt (event G j b) (event G i a)) := d.order.irrefl _ (here G i a)
    (d.order.trans _ _ _ (here G i a) (here G j b) (here G i a) l r)
  rcases Words.triN G i j with r|rfl|r
  · exact .inl r
  · cases a <;> cases b
    · exact (d.order.irrefl _ (here G _ _) l).elim
    · exact .inr ⟨rfl,rfl,rfl⟩
    · exact (no (seqLt G (.inr ⟨rfl,rfl,rfl⟩))).elim
    exact (d.order.irrefl _ (here G _ _) l).elim
  exact (no (seqLt G (.inl r))).elim

theorem notLast (d : Paid (old G)) {s} (h : (old G).has s) : ¬(old G).lt (last G) s := by
  rcases view G h with rfl | ⟨i,b,rfl⟩
  · exact d.order.irrefl _ h
  exact fun l => d.order.irrefl _ h (d.order.trans _ _ _ h (endHere G) h (prior G i b) l)

end
end R5TRPropagate
