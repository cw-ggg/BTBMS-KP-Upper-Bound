import R5PosClosurePrice
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 6200000
noncomputable section
namespace R5Pos.ClosureGraph
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO
open OrdinalBridge.TbmsLower.Beyond (Brick Valid mass_reach op_le)
open scoped Ordinal
open R5Pos.Closure (H diag lower)
open R5Pos.EnumGraph (pair slide_pair Match Controlled)
open R5Pos.Graph (total)
open R5TRExtraComplete (globalWO)
variable {V X Y : Diagram} {m : List Diagram} {a θ β : Ordinal.{0}} {b : Brick}
open VerticalGraph (member_bound small)
open OrdinalBridge.TbmsLower.Beyond (decor)

theorem rank (ok : Match b (H θ)) (g : Valid m) (nz : m ≠ []) (v : 0 < V.length) (p : Path D (V ++ block b V m)) :
    R (V ++ block b V m) = cost (θ+mass m) (R V) := (evaluate ok g).2 nz v p

theorem cost_ge (θ a : Ordinal.{0}) : θ ≤ cost θ a := by
  apply le_of_forall_lt
  intro i hi
  have t : i < (H θ).fn 0 := hi.trans_le Closure.first_strict.le_apply
  have h := Closure.above hi.ne_bot
  rw [h,derivFamily_zero] at t
  exact t.trans_le (nfpFamily_le_fp (f:=lower θ) (fun j => (H j.val).continuous.monotone) bot_le
    (fun j => (cost_fixed j.property _).le))

theorem mass_bound (ok : Match b (H θ)) (v : 0 < V.length) (g : Valid m) (p : Path D (V ++ block b V m)) :
    mass m ≤ R (V ++ block b V m) := by
  by_cases z : m = []
  · rw [z,mass];exact bot_le
  rw [rank ok g z v p];exact le_add_self.trans (cost_ge ..)

theorem shorter (b : Brick) (X : Diagram) (h : Y ∈ m) : Y.length < (X ++ block b X m).length := by
  induction m using List.reverseRecOn with
  | nil => contradiction
  | append_singleton P A ih =>
    rw [endSeat,List.length_append]
    rcases List.mem_append.mp h with t|t
    · exact (ih t).trans_le (Nat.le_add_right ..)
    obtain rfl := List.mem_singleton.mp t
    simp [seat,EnumGraph.pair];omega

theorem member_lt (ok : Match b (H θ)) (ne : 0 < X.length) (g : Valid m) (p : Path D (X ++ block b X m))
    (h : Y ∈ m) : R Y < R (X ++ block b X m) := by
  apply ((member_bound h).trans (mass_bound ok ne g p)).lt_of_ne
  exact fun e => (shorter b X h).ne (congrArg List.length (TR.same_rank (g Y h) p e))

theorem small_add (h : θ < total) (u : ∀ X ∈ m, R X < total) : θ + mass m < total := by
  have p := Ordinal.isPrincipal_add_omega0_opow total
  rw [show ω ^ total = total from Deep.epsilon globalWO] at p
  exact p h (small u)

theorem controlled (ok : Match b (H θ)) (h : θ < total) (g : Valid m) (u : ∀ X ∈ m, R X < total) :
    Controlled (asBrick b m) (H (θ+mass m)) :=
  ⟨(evaluate ok g).1,Closure.closed globalWO (small_add h u)⟩

theorem gap (ok : Match b (H θ)) (h : θ < total) (v : 0 < V.length) (g : Valid m) (p : Path D (V ++ block b V m)) :
    R (V ++ block b V m) < total ↔ R V < total ∧ ∀ X ∈ m, R X < total := by
  refine ⟨fun t => ⟨(block_strict p).trans t,fun _ i => (member_lt ok v g p i).trans t⟩,?_⟩
  rintro ⟨t,u⟩
  have a := (evaluate ok g).1.upper v p (a:=R V) (H _).normal.strictMono.le_apply
  exact a.trans_lt (Closure.fn_closed globalWO (small_add h u) (Vertical.add_one globalWO t))

theorem exclude (ok : Match b (H θ)) (h : θ < total) (v : 0 < V.length) (g : Valid m) (p : Path D (V ++ block b V m)) :
    R (V ++ block b V m) ≠ total := by
  intro e
  exact e.not_lt ((gap ok h v g p).mpr ⟨(block_strict p).trans_eq e,fun _ i => (member_lt ok v g p i).trans_eq e⟩)

abbrev join (b : Brick) (V : Diagram) (m P : List Diagram) (Y : Diagram) :=
  decor V (EnumGraph.asBrick (asBrick b m) P) Y

theorem join_prefix (b : Brick) (V : Diagram) (m P : List Diagram) (Y : Diagram) :
    V ++ block b V m <+: join b V m P Y := by
  have t : block b V m <+: EnumGraph.block (asBrick b m) V P := by
    induction P using List.reverseRecOn with
    | nil => exact List.prefix_refl _
    | append_singleton P Z ih => rw [EnumGraph.snoc];exact ih.trans (List.prefix_append ..)
  rw [join,decor]
  apply List.IsPrefix.trans _ (List.prefix_append ..)
  obtain ⟨z,u⟩ := t
  exact ⟨z,by rw [List.append_assoc,u];rfl⟩

variable {P : List Diagram}

theorem join_gap (ok : Match b (H θ)) (h : θ < total) (v : V ≠ []) (g : Valid m) (e : Valid P)
    (q : Path D Y) (p : Path D (join b V m P Y)) :
    R (join b V m P Y) < total ↔
      R V < total ∧ R Y < total ∧ (∀ X ∈ m, R X < total) ∧ ∀ X ∈ P, R X < total := by
  have s := Path.ofPrefix (join_prefix b V m P Y)
  constructor
  · intro l
    have u := ((gap ok h (List.length_pos_iff.mpr v) g (p.trans s)).mp ((Star.down p s).trans_lt l)).2
    obtain ⟨a,c,d⟩ := (EnumGraph.decor_gap (controlled ok h g u) v e q p).mp l
    exact ⟨a,c,u,d⟩
  rintro ⟨a,c,u,d⟩
  exact (EnumGraph.decor_gap (controlled ok h g u) v e q p).mpr ⟨a,c,d⟩

theorem join_ne (ok : Match b (H θ)) (h : θ < total) (v : V ≠ []) (g : Valid m) (e : Valid P)
    (q : Path D Y) (p : Path D (join b V m P Y)) : R (join b V m P Y) ≠ total := by
  intro f
  have s := Path.ofPrefix (join_prefix b V m P Y)
  have u : ∀ X ∈ m, R X < total := fun _ i =>
    (member_lt ok (List.length_pos_iff.mpr v) g (p.trans s) i).trans_le ((Star.down p s).trans_eq f)
  exact EnumGraph.decor_ne (controlled ok h g u) v e q p f

open OrdinalBridge.TbmsLower.Beyond (triadBrick)

theorem origin : Match triadBrick (H 0) := by rw [Closure.zero];exact EnumGraph.match_stage 0

theorem original (v : V ≠ []) (g : Valid m) (e : Valid P) (q : Path D Y) (p : Path D (join triadBrick V m P Y)) :
    R (join triadBrick V m P Y) ≠ total := join_ne origin (Vertical.pos globalWO) v g e q p

#print axioms rank
#print axioms gap
#print axioms join_gap
#print axioms original
end R5Pos.ClosureGraph
