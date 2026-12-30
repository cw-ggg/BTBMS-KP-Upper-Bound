import R5PosUniformHull
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000
noncomputable section
namespace R5Pos.UniformGraph
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO
open OrdinalBridge.TbmsLower.Beyond (Brick Valid mass_reach op_le)
open scoped Ordinal
open R5Pos.Uniform
open R5Pos.EnumGraph (pair slide_pair Match Controlled)
open R5Pos.Graph (total)
open R5TRExtraComplete (globalWO)
variable {V X Y : Diagram} {m : List Diagram} {a θ β : Ordinal.{0}} {b : Brick}
open ClosureGraph (join asBrick block block_strict join_prefix top)
open OrdinalBridge.TbmsLower.Beyond (bound_decor)
variable {n : ℕ} {P : List Diagram} {x : Ordinal.{0}}

theorem small (f : Joint x) (h : ∀ Z ∈ m, R Z < x) : mass m < x := by
  induction m with
  | nil => exact ((Uniform.stage 0).H x).pos.trans_eq (f 0)
  | cons Z m ih =>
    rw [mass]
    exact Uniform.add f (((isNormal_opow one_lt_omega0).strictMono (h _ List.mem_cons_self)).trans_eq (Uniform.eps f))
      (ih fun _ u => h _ (List.mem_cons_of_mem _ u))

def Below (x : Ordinal.{0}) (V : Diagram) (m P : List Diagram) (Y : Diagram) :=
  R V < x ∧ R Y < x ∧ (∀ Z ∈ m, R Z < x) ∧ ∀ Z ∈ P, R Z < x

theorem inputs (ok : Match b ((Uniform.stage n).H θ)) (v : V ≠ []) (g : Valid m) (e : Valid P)
    (q : Path D Y) (p : Path D (join b V m P Y)) : Below (R (join b V m P Y)) V m P Y := by
  have u := EnumGraph.inputs v q p
  have l := List.length_pos_iff.mpr v
  refine ⟨u.1,u.2,?_,?_⟩
  · intro Z h
    have a := Path.ofPrefix (join_prefix b V m P Y)
    have r := p.trans a
    have price := ((Uniform.stage n).evaluate ok g).2 (List.ne_nil_of_mem h) l r
    apply lt_of_lt_of_le _ (Star.down p a)
    have cmp := (VerticalGraph.member_bound h).trans (le_add_self.trans
      (((Uniform.stage n).index_le _ _).trans_eq price.symm))
    exact cmp.lt_of_ne fun t => (ClosureGraph.shorter b V h).ne (congrArg List.length (same_rank (g Z h) r t))
  intro Z h
  have r : Path D (V ++ EnumGraph.block (asBrick b m) V P) := p.trans (Path.append _ _)
  have bound : mass P ≤ R (V ++ EnumGraph.block (asBrick b m) V P) := by
    apply le_of_forall_lt
    intro t ht
    have a := EnumGraph.block_fixed ((Uniform.stage n).evaluate ok g).1 l e r ht
    let F := (Uniform.stage n).H (θ+mass m)
    exact F.strict.le_apply.trans_lt (((F.regular t).strictMono (bot_le.trans_lt (EnumGraph.block_strict r))).trans_eq a)
  have cmp := (VerticalGraph.member_bound h).trans bound
  refine lt_of_lt_of_le (cmp.lt_of_ne ?_) (Star.down p (Path.append _ _))
  exact fun t => (EnumGraph.shorter (asBrick b m) V h).ne (congrArg List.length (same_rank (e Z h) r t))

theorem join_gap (f : Joint x) (ok : Match b ((Uniform.stage n).H θ)) (l : θ < x)
    (v : V ≠ []) (g : Valid m) (e : Valid P) (q : Path D Y) (p : Path D (join b V m P Y)) :
    R (join b V m P Y) < x ↔ Below x V m P Y := by
  obtain ⟨a,c,d,k⟩ := inputs ok v g e q p
  refine ⟨fun h => ⟨a.trans h,c.trans h,fun _ i => (d _ i).trans h,fun _ i => (k _ i).trans h⟩,?_⟩
  rintro ⟨r,t,u,w⟩
  let F := (Uniform.stage n).H (θ+mass m)
  have bd := bound_decor (F.regular _) (EnumGraph.bounded ((Uniform.stage n).evaluate ok g).1 P e)
    (List.length_pos_iff.mpr v) q p (a:=R V) (F.regular _).strictMono.le_apply
  have hi := Uniform.add f r (((isNormal_opow one_lt_omega0).strictMono t).trans_eq (Uniform.eps f))
  exact bd.trans_lt (((F.regular _).strictMono hi).trans_eq (normal_at f n (Uniform.add f l (small f u)) (small f w)))

theorem join_ne (f : Joint x) (ok : Match b ((Uniform.stage n).H θ)) (l : θ < x)
    (v : V ≠ []) (g : Valid m) (e : Valid P) (q : Path D Y) (p : Path D (join b V m P Y)) :
    R (join b V m P Y) ≠ x := by
  rintro rfl
  exact lt_irrefl _ ((join_gap f ok l v g e q p).mpr (inputs ok v g e q p))

theorem top_gap (f : Joint x) (ok : Match b ((Uniform.stage n).H θ)) (v : 0 < V.length)
    (p : Path D (top b V)) : R (top b V) < x ↔ θ < x ∧ R V < x := by
  rw [(Uniform.stage n).top_rank ok v p,←max_lt_iff]
  exact ⟨fun h => ((Uniform.stage n).jump_gt _).trans h,Uniform.jump_lt f n⟩

#print axioms join_gap
#print axioms join_ne
end R5Pos.UniformGraph
