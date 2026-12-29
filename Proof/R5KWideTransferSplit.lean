import R5KWideTransferStep

/-! 物理区间的分割律。晚阶段的动态费用可以沿同一放置回读。 -/
set_option autoImplicit false
noncomputable section
namespace R5KWideTransfer
open BTBMS R5KLowerRestart Route FairRun R5TRExtraComplete
variable {E G H : BTBMS.Std} {s t : ℕ}

theorem carried {x : X} (h : x.born ≤ s) (l : s ≤ t) :
    route.pos x t = route.carry s t (route.pos x s) := by
  have k := route.forward l (width h)
  rw [node_pos h] at k
  exact (congrArg (fun a => route.pos a t) k.symm).trans
    (route.node_spec (route.follow_width l (width h))).2

theorem recover {F : Forest} {L K : Pack} (h : L.Read s) (l : s ≤ t)
    (sub : ∀ d ∈ L.rows, d ∈ K.rows) (v : route.Display t F K.rows) :
    route.Display s F L.rows := by
  obtain ⟨z,d⟩ := v
  refine ⟨compose z (route.carry s t),fun e he => ?_⟩
  obtain ⟨b,c,p,w,k⟩ := h _ he
  have a := d _ (sub _ he)
  have eq : e.2.2 (fun x => z (route.pos x t)) =
      e.2.2 (fun x => (compose z (route.carry s t)) (route.pos x s)) := by
    rw [k]
    apply (Certificate.scope w.1).eq
    intro i u
    exact congrArg z (carried (route.node_spec (u.trans_le (w.bounds.1.trans w.bounds.2))).1 l)
  dsimp only [Visible] at a
  rw [eq,carried b l,carried c l] at a
  exact a

theorem Step.exact (h : Step E G) (L : Pack) (a : L.Read s) : Seen E G L s := by
  obtain ⟨k,w⟩ := h.2 L
  obtain ⟨_,F,b,c,d⟩ := w (max k s) (le_max_left ..)
  exact ⟨a,F,b,c,recover a (le_max_right ..) (fun _ u => u) d⟩

theorem Step.split (v : Step E G) (H : BTBMS.Std) : Step E H ∨ Step H G := by
  by_cases h : Step E H
  · exact .inl h
  by_cases l : H.val < E.val
  · have m : G.val < H.val := lt_of_not_ge fun a => h (v.lower a)
    have bad : ∃ K : Pack, ∃ s, K.Read s ∧ ¬Seen E H K s := by
      by_contra! b
      refine h ⟨l,fun K => ?_⟩
      obtain ⟨k,r⟩ := K.late
      exact ⟨k,fun t f => b _ _ (r t f)⟩
    obtain ⟨K,s,u,b⟩ := bad
    refine .inr ⟨m,fun L => ?_⟩
    obtain ⟨k,r⟩ := v.2 (K.merge L)
    refine ⟨max k s,fun t f => ?_⟩
    obtain ⟨a,F,p,q,d⟩ := r t ((le_max_left ..).trans f)
    obtain ⟨z,D⟩ := d
    have low : F.val < H.val := by
      apply lt_of_not_ge
      intro g
      have ds : route.Display t F.val K.rows := ⟨z,fun x hx => D x (List.mem_append_left _ hx)⟩
      exact b ⟨u,F,p,g,recover u ((le_max_right ..).trans f) (K:=K) (fun _ v => v) ds⟩
    exact ⟨fun x hx => a x (List.mem_append_right _ hx),F,low,q,z,
      fun x hx => D x (List.mem_append_right _ hx)⟩
  have le := not_lt.mp l
  refine .inr ⟨v.1.trans_le le,fun L => ?_⟩
  obtain ⟨k,r⟩ := v.2 L
  refine ⟨k,fun t f => ?_⟩
  obtain ⟨a,F,p,q,d⟩ := r t f
  exact ⟨a,F,p.trans_le le,q,d⟩

def Point (E : BTBMS.Std) := ∀ G : BTBMS.Std, G.val < E.val → Step E G

structure Cut (E : BTBMS.Std) where
  here : BTBMS.Std
  le : here.val ≤ E.val
  point : Point here
  iff_lt : ∀ G, Step E G ↔ G.val < here.val

def cut (E : BTBMS.Std) : Cut E := by
  let T : Set BTBMS.Std := {G | ¬Step E G}
  have no : E ∈ T := fun h => lt_irrefl _ h.1
  let q := globalWO.wf.has_min T ⟨E,no⟩
  let y := q.choose
  have bad : ¬ Step E y := q.choose_spec.1
  have low (G : BTBMS.Std) (h : G.val < y.val) : Step E G :=
    Classical.byContradiction fun m => q.choose_spec.2 G m h
  exact ⟨y,not_lt.mp (q.choose_spec.2 E no),fun G h => ((low G h).split y).resolve_left bad,
    fun G => ⟨fun a => lt_of_not_ge fun l => bad (a.lower l),low G⟩⟩

#print axioms Step.split
#print axioms cut
end R5KWideTransfer
