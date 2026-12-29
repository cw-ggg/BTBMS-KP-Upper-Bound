import R5KFairMobilePairsRaw
set_option autoImplicit false
noncomputable section
namespace R5KFairMobilePairs
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobile Point
open R5KLowerRestart.FairRun (X)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
namespace Raw
variable {x y : Raw} {a : Head} {P : Point → Prop} {f g : Point → Point}
def onPts (P : Point → Prop) (x : Raw) := ∀ p ∈ x.pts, P p
noncomputable def act (f : Point → Point) : Raw → Raw
  | .leaf a => .leaf (a.map id f)
  | .add x y => .add (act f x) (act f y)
@[simp] theorem shape_act (f : Point → Point) (x : Raw) : (act f x).shape = x.shape := by
  induction x with
  | leaf a => cases a <;> rfl
  | add => simp_all [shape,act]
@[simp] theorem pts_act (f : Point → Point) (x : Raw) : (act f x).pts = x.pts.map f := by
  induction x with
  | leaf a => cases a <;> rfl
  | add => simp_all [pts,act]
@[simp] theorem act_act (g f : Point → Point) (x : Raw) : act g (act f x) = act (g ∘ f) x :=
  inj (by simp) (by simp)
theorem act_ext (h : ∀ p ∈ x.pts, f p = g p) : act f x = act g x :=
  inj (by simp) (by rw [pts_act,pts_act,List.map_inj_left]; exact h)
theorem act_eq (h : ∀ p ∈ x.pts, f p = p) : act f x = x :=
  inj (by simp) (by rw [pts_act, List.map_congr_left (g := id) h,List.map_id])
@[simp] theorem act_pack (f : Point → Point) (a : Head) (l : List Raw) :
    act f (pack a l) = pack (a.map id f) (l.map (act f)) := by
  induction l <;> simp_all [pack,act]

theorem onPts.kid (h : onPts P x) (m : y ∈ x.kids) : onPts P y := fun _ e => h _ (kid_sub m e)
theorem onPts.hd (h : onPts P x) : onPts P (leaf x.head) := fun _ e => h _ (head_sub x e)
theorem lex {α : Type} [LinearOrder α] {P : α → Prop} {f : α → α}
    (m : StrictMonoOn f {i | P i}) {u v : List α} (i : ∀ a ∈ u, P a) (j : ∀ b ∈ v, P b)
    (h : u < v) : u.map f < v.map f := by
  induction u generalizing v with
  | nil => cases v <;> simp_all only [List.map_nil,List.map_cons,List.nil_lt_cons,lt_self_iff_false]
  | cons a l ih =>
    cases v with
    | nil => simp at h
    | cons b r =>
      rw [List.cons_lt_cons_iff] at h
      rw [List.map_cons,List.map_cons,List.cons_lt_cons_iff]
      rcases h with e|⟨rfl,e⟩
      · exact .inl (m (i _ List.mem_cons_self) (j _ List.mem_cons_self) e)
      exact .inr ⟨rfl,ih (fun _ l => i _ (List.mem_cons_of_mem _ l))
        (fun _ l => j _ (List.mem_cons_of_mem _ l)) e⟩
variable (m : StrictMonoOn f {p | P p})
include m

theorem lt_act (i : onPts P x) (j : onPts P y) (h : x < y) : act f x < act f y := by
  change x.key < y.key at h
  change (act f x).key < (act f y).key
  simp only [key,Prod.Lex.lt_iff,ofLex_toLex,pts_act,shape_act] at h ⊢
  exact h.imp_right fun t => ⟨t.1,lex m i j t.2⟩
theorem eq_act (i : onPts P x) (j : onPts P y) : act f x = act f y ↔ x = y := by
  rcases lt_trichotomy x y with h|rfl|h
  · exact iff_of_false (lt_act m i j h).ne h.ne
  · simp
  exact iff_of_false (lt_act m j i h).ne' h.ne'
theorem within_act (i : onPts P x) (j : onPts P (leaf a)) :
    within (a.map id f) (act f x) ↔ within a x := by
  cases a with
  | inl n =>
    change (∃ k, act f x = pure k ∧ Mem R5KFairOrdinal.V k n) ↔ _
    apply exists_congr; intro k
    exact and_congr (eq_act m i (x := x) (y := pure k) (by intro _ h; cases h)) Iff.rfl
  | inr p =>
    change prior (act f x) (f p) ↔ prior x p
    simp only [prior,pts_act,List.forall_mem_map]
    exact forall_congr' fun q => forall_congr' fun l => m.lt_iff_lt (i _ l) (j _ List.mem_cons_self)

theorem rel_act (i : onPts P x) (j : onPts P y) : rel (act f x) (act f y) ↔ rel x y := by
  have h := congrArg (act f) (pack_self y).symm; rw [act_pack] at h
  rw [h,rel,head_pack,kids_pack,within_act m i j.hd,rel]
  apply or_congr_right'; intro _; rw [List.mem_map]
  exact ⟨fun ⟨_,e,b⟩ => (eq_act m (j.kid e) i).mp b ▸ e,fun b => ⟨_,b,rfl⟩⟩

theorem valid_act (i : onPts P x) (v : Valid x) : Valid (act f x) := by
  induction v with
  | build a l ord _ e ih =>
    have k {u : Raw} (r : u ∈ l) := i.kid (show u ∈ (pack a l).kids by simpa using r)
    have j := i.hd; rw [head_pack] at j
    rw [act_pack]
    apply Valid.build
    · rw [List.pairwise_map]; exact List.Pairwise.imp_of_mem (fun h b => lt_act m (k h) (k b)) ord
    · intro u h; obtain ⟨_,b,rfl⟩ := List.mem_map.mp h; exact ih _ b (k b)
    intro u h; obtain ⟨_,b,rfl⟩ := List.mem_map.mp h
    rw [extra,pts_act,within_act m (k b) j]; simpa [extra] using e _ b
end Raw
end R5KFairMobilePairs
