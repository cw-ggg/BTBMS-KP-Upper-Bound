import R5TranslateAtomsRead
import R5TranslateProgramUnified

/-! 原行和数值叶各支的源式都有同一模型中的数界。不假设配对码支配其分量。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateAtoms
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef Parse Truth
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5AdmissibleSemantics
open R5TranslateImp
open R5TranslateSymbols (P fuel)
open R5TranslateRows (add plus_step plus_zero)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
open R5TranslateVerified (T paProg)
open R5TranslateEnd (mark)

include R in
theorem finite_image {f : N L → N L} {g : Obj V} (u : R5UpperTranslation.GraphOf L f g)
    (a : N L) : ∃b, ∀i, i<a → f i < b := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  let H := L.H.innerCore
  let Q := fun z => ∃b, Mem (inL V) b L.H.natural ∧ ∀i, Mem (inL V) i z →
    ∀x, Mem (inL V) x L.H.natural → Graph.Entry (inL V) g i x → Mem (inL V) x b
  have p : Def (inL V) {id} Q := by unfold Q; kp_form
  suffices q : Q a.val by
    obtain ⟨b,m,h⟩ := q
    exact ⟨⟨b,m⟩,fun i s => (order L R _ _).mpr (h _ ((order L R _ _).mp s) _ (f i).property
      ((u i _).mpr rfl))⟩
  refine H.kp.nat_induct H.least (.small p) ?_ ?_ _ a.property
  · intro z hz
    exact ⟨_,a.property,fun _ m => (hz _ m).elim⟩
  rintro j m ⟨b,mb,h⟩ z s
  let k : N L := ⟨j,m⟩
  let y : N L := ⟨b,mb⟩
  let d := max y (f k)
  have gt : d < R.S d := by rw [R.s]; exact R.M.lt_next _
  refine ⟨_,(R.S d).property,?_⟩
  intro i l x n e
  apply (order L R ⟨x,n⟩ _).mp
  rcases (s i).mp l with v|rfl
  · exact (((order L R ⟨x,n⟩ y).mpr (h i v x n e)).trans_le (le_max_left _ _)).trans gt
  rw [(u k ⟨x,n⟩).mp e]
  exact lt_of_le_of_lt (le_max_right _ _) gt

theorem bound_pr {f : Raw.Func} (p : Raw.PR f) (h a : N L) :
    ∃ b, ∀ i, i<a → f R (R.pair h i)<b := by
  obtain ⟨_,q⟩ := slice L R p h
  exact finite_image R q a

def Source (h i p : N L) :=
  let a := R.right (slot R h i)
  let x := R.left a
  p = stmt R h i ∨ p = paProg.val R x ∨ p = T.eval R T.inductionSchema a ∨
  p = T.eval R T.compSchema a ∨ p = R.left (R.right (R.right a)) ∨
  (∃z, z<x ∧ p = T.eval R T.sentence z)

theorem sources (h : N L) : ∃m, ∀i, i<R.S (top R h) → ∀p, Source R h i p → p<m := by
  let n := R.S (top R h)
  have w := slotProg.pr.right
  obtain ⟨s,hs⟩ := bound_pr R slotProg.pr.left h n
  obtain ⟨u,hu⟩ := bound_pr R (paProg.pr.comp w.left) h n
  obtain ⟨v,hv⟩ := bound_pr R (T.inductionSchema.pr.comp w) h n
  obtain ⟨c,hc⟩ := bound_pr R (T.compSchema.pr.comp w) h n
  obtain ⟨d,hd⟩ := bound_pr R w.right.right.left h n
  obtain ⟨x,hx⟩ := bound_pr R w.left h n
  obtain ⟨q,hq⟩ := bound_pr R (T.sentence.pr.comp Raw.PR.id.right) h x
  refine ⟨max s (max u (max v (max c (max d q)))),?_⟩
  intro i l p a
  rcases a with rfl|rfl|rfl|rfl|rfl|⟨z,b,rfl⟩
  · exact lt_max_of_lt_left (hs i l)
  · exact lt_max_of_lt_right (lt_max_of_lt_left (hu i l))
  · exact lt_max_of_lt_right (lt_max_of_lt_right (lt_max_of_lt_left (hv i l)))
  · exact lt_max_of_lt_right (lt_max_of_lt_right (lt_max_of_lt_right (lt_max_of_lt_left (hc i l))))
  · exact lt_max_of_lt_right (lt_max_of_lt_right (lt_max_of_lt_right (lt_max_of_lt_right
      (lt_max_of_lt_left (hd i l)))))
  have t := hq z (b.trans (hx i l))
  rw [R.right_pair] at t
  exact lt_max_of_lt_right (lt_max_of_lt_right (lt_max_of_lt_right (lt_max_of_lt_right
    (lt_max_of_lt_right t))))

/-- 所有原叶及其各算术源式的向下闭包。`x` 是任意内部子码。 -/
def Within (h b : N L) := ∀i, i<R.S (top R h) → ∀p, Source R h i p →
  ∀x, x≤p → R.left (R.right x) < b

theorem bound (h extra : N L) : ∃b, extra<b ∧ Within R h b := by
  obtain ⟨m,e⟩ := sources R h
  obtain ⟨a,u⟩ := bound_pr R Raw.PR.id.right.right.left h m
  have l : extra<R.S extra := by rw [R.s]; exact R.M.lt_next _
  refine ⟨max (R.S extra) a,lt_max_of_lt_left l,?_⟩
  intro i j p s x r
  have t := u x (r.trans_lt (e i j p s))
  rw [R.right_pair] at t
  exact lt_max_of_lt_right t

variable {R} {h b i k x y : N L}

theorem Within.row (u : Within R h b) (l : i<R.S (top R h))
    (p : R5TranslateVerified.Rel R (mark R k) x y ≤ stmt R h i) : k<b := by
  have v := u i l (stmt R h i) (.inl rfl) _ p
  simp only [R5TranslateVerified.Rel,R.right_pair,R.left_pair,mark] at v
  have a (z : N L) : z < R.S z := by rw [R.s]; exact R.M.lt_next _
  exact (a _).trans ((a _).trans ((a _).trans ((a _).trans ((a _).trans v))))

end
end R5TranslateAtoms
