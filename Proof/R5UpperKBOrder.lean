import KPLevels.Recursor

/-! 非标准有限字的逐位比较。终止符取 ω，严格大于每个数。 -/
set_option autoImplicit false
namespace R5UpperKB
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef
variable {U : Type} {V : Relation U} {w x y z i j a b : U}

/-- `rows` 是模型中的表，`box` 给行量词一个集合界。`letter` 只是读数记法。 -/
structure Words (V : Relation U) (w : U) where
  rows : U
  box : U
  good : U
  letter : U → U → U
  read : ∀ x i a, Mem V x w → Mem V i w →
    ((∃ f, Mem V f box ∧ Graph.Entry V rows x f ∧ Graph.Entry V f i a) ↔ letter x i = a)
  bound : ∀ x i, Mem V x w → Mem V i w → Upto V w (letter x i)
  stop : ∀ x i j, Mem V x w → Mem V i w → Mem V j w → Mem V i j →
    letter x i = w → letter x j = w
  unique : ∀ x y, Mem V x w → Mem V y w → Mem V x good → Mem V y good →
    (∀ i, Mem V i w → letter x i = letter y i) → x = y

namespace Words
variable (T : Words V w)

def Agree (x y i : U) := ∀ j, Mem V j i → T.letter x j = T.letter y j

def Lex (x y : U) := ∃ i, Mem V i w ∧ T.Agree x y i ∧ Mem V (T.letter x i) (T.letter y i)

def Earlier (x y : U) :=
  (¬Mem V x T.good ∧ (Mem V y T.good ∨ Mem V x y)) ∨
  (Mem V x T.good ∧ Mem V y T.good ∧ T.Lex x y)

def Compare (r : U) := ∀ x y, Mem V x w → Mem V y w →
  (Graph.Entry V r x y ↔ T.Earlier x y)

variable [Nonempty U] (H : Core V) (S : Words V H.omega)

theorem numOrd {x : U} (m : Mem V x H.omega) : Head.Ord V x := PairLex.member_ord H.ord m

theorem digitOrd (mx : Mem V x H.omega) (mi : Mem V i H.omega) : Head.Ord V (S.letter x i) := by
  rcases S.bound x i mx mi with h|h
  · exact numOrd H h
  rw [h]; exact H.ord

theorem first (mx : Mem V x H.omega) (my : Mem V y H.omega)
    (ne : ∃ i, Mem V i H.omega ∧ S.letter x i ≠ S.letter y i) :
    ∃ i, Mem V i H.omega ∧ S.Agree x y i ∧ S.letter x i ≠ S.letter y i := by
  obtain ⟨cap,c⟩ := H.kp.successor H.omega
  let P := fun i => Mem V i H.omega ∧ ∃ a, Mem V a cap ∧
    (∃ f, Mem V f S.box ∧ Graph.Entry V S.rows x f ∧ Graph.Entry V f i a) ∧
    ¬∃ f, Mem V f S.box ∧ Graph.Entry V S.rows y f ∧ Graph.Entry V f i a
  have eq (i) (mi : Mem V i H.omega) : P i ↔ S.letter x i ≠ S.letter y i := by
    constructor
    · rintro ⟨_,a,_,u,v⟩ e
      exact v ((S.read _ _ _ my mi).mpr (e.symm.trans ((S.read _ _ _ mx mi).mp u)))
    exact fun h => ⟨mi,_,(c _).mpr (S.bound x i mx mi),(S.read _ _ _ mx mi).mpr rfl,
      fun u => h ((S.read _ _ _ my mi).mp u).symm⟩
  obtain ⟨i,m,e⟩ := ne
  have d : Def V {id} P := by unfold P; kp_form
  obtain ⟨j,p,h⟩ := H.kp.minimal (.small d) ⟨i,(eq i m).mpr e⟩
  exact ⟨j,p.1,fun k l => not_ne_iff.mp (fun t => h _ l ((eq _ (H.ord.1 _ p.1 _ l)).mpr t)),
    (eq _ p.1).mp p⟩

theorem lex_trans (mz : Mem V z H.omega)
    (p : S.Lex x y) (q : S.Lex y z) : S.Lex x z := by
  obtain ⟨i,mi,e,a⟩ := p
  obtain ⟨j,mj,f,b⟩ := q
  rcases H.kp.compare (numOrd H mi) (numOrd H mj) with h|h|h
  · exact ⟨i,mi,fun k l => (e k l).trans (f k ((numOrd H mj).1 _ h _ l)),f i h ▸ a⟩
  · subst j
    exact ⟨i,mi,fun k l => (e k l).trans (f k l),(digitOrd H S mz mi).1 _ b _ a⟩
  exact ⟨j,mj,fun k l => (e k ((numOrd H mi).1 _ h _ l)).trans (f k l),(e j h).symm ▸ b⟩

theorem linear {r : U} (read : S.Compare r) : Linear V H.omega r := by
  constructor
  · intro x m h
    rcases (read x x m m).mp h with ⟨n,k|k⟩|⟨_,_,i,_,_,k⟩
    · exact n k
    · exact H.kp.no_self _ k
    exact H.kp.no_self _ k
  · intro x y z mx my mz p q
    apply (read x z mx mz).mpr
    rcases (read x y mx my).mp p with ⟨n,h⟩|⟨a,b,h⟩
    · left
      refine ⟨n,?_⟩
      rcases (read y z my mz).mp q with ⟨l,t|t⟩|⟨_,t,_⟩
      · exact .inl t
      · exact .inr ((numOrd H mz).1 _ t _ (h.resolve_left l))
      exact .inl t
    obtain ⟨_,d,f⟩ := ((read y z my mz).mp q).resolve_left (fun t => t.1 b)
    exact .inr ⟨a,d,lex_trans H S mz h f⟩
  intro x y mx my
  rw [read _ _ mx my,read _ _ my mx]
  by_cases a : Mem V x S.good <;> by_cases b : Mem V y S.good
  · by_cases e : x = y
    · exact .inr (.inl e)
    have ne : ∃ i, Mem V i H.omega ∧ S.letter x i ≠ S.letter y i := by
      by_contra! t
      exact e (S.unique x y mx my a b t)
    obtain ⟨i,m,p,n⟩ := first H S mx my ne
    rcases H.kp.compare (digitOrd H S mx m) (digitOrd H S my m) with h|h|h
    · exact .inl (.inr ⟨a,b,i,m,p,h⟩)
    · exact (n h).elim
    exact .inr (.inr (.inr ⟨b,a,i,m,fun j t => (p j t).symm,h⟩))
  · exact .inr (.inr (.inl ⟨b,.inl a⟩))
  · exact .inl (.inl ⟨a,.inl b⟩)
  rcases H.kp.compare (numOrd H mx) (numOrd H my) with t|t|t
  · exact .inl (.inl ⟨a,.inr t⟩)
  · exact .inr (.inl t)
  exact .inr (.inr (.inl ⟨b,.inr t⟩))

end Words
end R5UpperKB
