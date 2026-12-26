import R5TranslateNumberSupport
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
open R5TranslateRows (add plus_step plus_zero step_plus)
open R5TranslateLeaves (Equations)

/-- 加强头采用两次后继递归，旧算术叶用 PA.add。两种译码在整个数域上一致。 -/
theorem double (x : N L) : twice R x = add R x x := by
  have f : Geo.Fn R.M (twice R) := R5TranslateRows.fn_arith R
    (fun a b => (R.total twiceCode twice_ns (R.pair a b)).choose) twiceCode
    (fun _ _ => (R.total _ twice_ns _).choose_spec) R.zero
  have g : Geo.Fn R.M (fun y => add R y y) := by
    apply R.M.graph
    intro a b s t
    have u := R.run_def PA.add (Geo.Fn.pair s s) t
    refine u.of_eq (fun i => ?_)
    rw [← R.p]
    have m := (PA.numbers R.toRaw).add_eval (a i) (a i)
    exact ⟨R.functional _ _ _ _ m,fun e => e ▸ m⟩
  refine R.M.ind (f.eq g) ?_ ?_ x
  · rw [← R.z,twice_zero,plus_zero]
  intro i h
  rw [← R.s,twice_succ,plus_step,step_plus,h]

theorem join_eq (x y : N L) : join R x y = R5TranslateLeaves.P R x y := by
  simp only [join,T.join,T.plus4,T.eval,double,R.left_pair,R.right_pair]
  simp only [R5TranslateLeaves.P,R5TranslateLeaves.pairC,R5TranslateLeaves.twice,R5TranslateLeaves.T.s,R5TranslateLeaves.T.pair,R5TranslateLeaves.T.id,R5TranslateLeaves.T.l,R5TranslateLeaves.T.r,R.left_pair,R.right_pair]

theorem comp_eq (x y : N L) : comp R x y = R5TranslateLeaves.C R x y := by
  simp only [comp,T.compose,T.plus4,T.eval,double,R.left_pair,R.right_pair]
  simp only [R5TranslateLeaves.C,R5TranslateLeaves.compC,R5TranslateLeaves.twice,R5TranslateLeaves.T.s,R5TranslateLeaves.T.pair,R5TranslateLeaves.T.id,R5TranslateLeaves.T.l,R5TranslateLeaves.T.r,R.left_pair,R.right_pair]

theorem recu_eq (x y : N L) : recu R x y = R5TranslateLeaves.I R x y := by
  change R.S (join R x y) = _
  rw [join_eq]; rfl

theorem search_eq (x : N L) : search R x = R5TranslateLeaves.S R x := by
  simp only [search,T.search,T.plus4,T.eval,double]; rfl

theorem graph_eq (x : N L) : (T.graph T.arg).eval R x = R5TranslateLeaves.name R x := by
  rw [T.graph,eval_comp,eval_join,eval_comp,comp_eq,join_eq,comp_eq]
  unfold R5TranslateLeaves.name R5TranslateLeaves.idx
  rw [R5TranslateLeaves.comp_get,R5TranslateLeaves.pair_get,R5TranslateLeaves.comp_get]
  rfl

variable (P : Machine.Parts checker)

theorem runs_eq (same : Fuel P = Fuel D) (k x y : N L) :
    R5TranslateImp.runs (Fuel P) k x y ↔ ∃t, Machine.Yes R D k x y t := by
  rw [same]; simp only [Machine.Yes,pair_eq L R]; rfl

theorem graph_D (same : Fuel P = Fuel D) (k x y : N L) :
    graph R P k x y ↔ R5TranslateLeaves.Graph R k x y := by
  rw [graph,graph_eq,runs_eq R P same]; rfl

theorem laws_D (same : Fuel P = Fuel D) (e : Equations R) (c d : N L) : Laws R P c d := by
  constructor <;> simp only [graph_D R P same,join_eq,comp_eq,recu_eq,search_eq]
  · exact e.1 c
  · exact e.2.1 c
  · simp only [runs_eq R P same]; exact e.2.2.1 c
  · exact e.2.2.2.1 c d
  · exact e.2.2.2.2.1 c d
  · exact e.2.2.2.2.2.1 c d
  · exact e.2.2.2.2.2.2.1 c d
  exact R5TranslateLeaves.search_full R e c
end
end R5TranslateNumber
