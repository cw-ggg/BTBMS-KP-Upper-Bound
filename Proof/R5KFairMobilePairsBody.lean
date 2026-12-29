import R5KFairMobilePairsModel
import R5KFairMobilePairsCode
import R5KFairMobilePairsBatch
set_option autoImplicit false
noncomputable section
namespace R5KFairMobilePairs
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobile Point
open R5KLowerRestart.FairRun (X)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open Raw
abbrev U := {x : Raw // ok x}
def V : Relation U := fun _ x y => rel x.val y.val
def body : Body := fun _ _ x y => rel (read x) (read y)
variable {x y : Obj} {w v : World} {n k : ℕ} {s : Pairs} {f : X → X}

theorem below (c : X) (x : Obj) : Below x c ↔ onPts (fun p => ∀ a ∈ p.key.names, a < c) (read x) := by
  unfold Below; rw [← read_names x]; simp only [names,List.forall_mem_flatMap,onPts]

theorem body_low : Low body := by
  intro v h x y c e
  change rel _ _ at e
  rw [below,below]; intro b p m
  rcases e with e|e
  · have j := head_sub (read y)
    cases i : (read y).head with
    | inl => rw [i] at e; obtain ⟨_,t,_⟩ := e; rw [t] at m; cases m
    | inr q =>
      rw [i] at e j
      have d : p < q := (show prior _ _ from e) p m
      have r : ∀ a ∈ q.key.names, a < c := b q (j List.mem_cons_self)
      rw [below_iff] at r ⊢
      have le : p.key ≤ q.key := (Point.lt.mp d).elim le_of_lt fun h => h.1.le
      refine lt_of_le_of_lt ?_ r
      rcases le.lt_or_eq with a|a
      · change p.key.code < q.key.code at a
        exact (Prod.Lex.lt_iff.mp a).elim le_of_lt fun j => j.1.le
      rw [a]
  exact b p (kid_sub e m)
theorem body_full : Full body := by
  intro v h x c b
  rw [body,read_cut,rel_cap]; intro p m
  apply Point.lt.mpr; left
  apply Prod.Lex.lt_iff.mpr; left
  change p.key.names.maximum < [c].maximum
  rw [List.maximum_singleton,← below_iff]; exact (below c x).mp b _ m

theorem av : Avail w x ↔ onPts (fun p => usable w p.key) (read x) := by
  unfold Avail; rw [← read_names x]; simp only [names,List.forall_mem_flatMap,onPts,usable]

def src (s : Pairs) (p : Point) := ∃ q, (p,q) ∈ s
def tgt (s : Pairs) (q : Point) := ∃ p, (p,q) ∈ s

theorem isoPt (h : Fit n s) : ∃ g : Point → Point, StrictMonoOn g {p | src s p} ∧
    ∀ p q, (p,q) ∈ s → g p = q := by
  have b := h.weaken (Nat.zero_le _)
  have pick (p) : ∃ q, src s p → (p,q) ∈ s := by
    by_cases d : src s p
    · obtain ⟨q,m⟩ := d; exact ⟨q,fun _ => m⟩
    exact ⟨p,fun e => (d e).elim⟩
  choose g r using pick
  exact ⟨g,fun x i y j => (b.highLt _ (r x i) _ (r y j)).mp,
    fun p q e => (b.highEq (r p ⟨q,e⟩) e).mp rfl⟩

def Aligns (s : Pairs) (u : U) (x : Raw) := ∃ g : Point → Point,
  (∀ p ∈ u.val.pts, (p,g p) ∈ s) ∧ act g u.val = x

theorem Aligns.sub {u : U} {x : Raw} {r : Pairs} (h : Aligns s u x) (e : s ⊆ r) :
    Aligns r u x := by obtain ⟨g,b,d⟩ := h; exact ⟨g,fun _ m => e (b _ m),d⟩

theorem Aligns.move {u : U} (h : Aligns s u (read x)) (t : Keep w v k f) (a : Avail w x) :
    Aligns (moveSet f s) u (read (shift f x)) := by
  obtain ⟨g,b,d⟩ := h
  exact ⟨place f ∘ g,fun p m => Finset.mem_image_of_mem (fun i => (i.1,place f i.2)) (b _ m),
    by rw [read_shift t a,← d,act_act]⟩

theorem Aligns.avail {u : U} (h : Aligns s u (read x)) (b : Board n w s) : Avail w x := by
  rw [av]; obtain ⟨g,r,d⟩ := h; rw [← d]; intro p m; rw [pts_act] at m
  obtain ⟨q,j,rfl⟩ := List.mem_map.mp m; exact b.right _ (r q j)

theorem atomic {i j : U} (b : Board n w s)
    (a : Aligns s i (read x)) (c : Aligns s j (read y)) :
    (i = j ↔ x = y) ∧ (Mem V i j ↔ rel (read x) (read y)) := by
  obtain ⟨g,m,r⟩ := isoPt b.toFit
  have val {u : U} {z : Raw} (h : Aligns s u z) : onPts (src s) u.val ∧ act g u.val = z := by
    obtain ⟨_,t,d⟩ := h
    exact ⟨fun _ e => ⟨_,t _ e⟩,(act_ext (fun _ e => r _ _ (t _ e))).trans d⟩
  obtain ⟨i',e⟩ := val a; obtain ⟨j',d⟩ := val c
  rw [← read_inj.eq_iff (a := x),← e,← d,eq_act m i' j',rel_act m i' j']
  exact ⟨Subtype.ext_iff,Iff.rfl⟩

theorem forth (b : Board (n+1) w s) (u : U) :
    ∃ x t, Avail w x ∧ s ⊆ t ∧ Board n w t ∧ Aligns t u (read x) := by
  obtain ⟨g,k,d⟩ := batch b.toFit b.zero u.val.pts
  let t := s ∪ (u.val.pts.map fun p => (p,g p)).toFinset
  have sub : s ⊆ t := Finset.subset_union_left
  have add {p} (e : p ∈ u.val.pts) : (p,g p) ∈ t := Finset.mem_union_right _
    (List.mem_toFinset.mpr (List.mem_map_of_mem (f := fun p => (p,g p)) e))
  have j : Board n w t := by
    refine ⟨d,sub b.zero,?_,?_⟩
    · intro i e; rcases Finset.mem_union.mp e with e|e; exact b.left _ e
      obtain ⟨p,l,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp e); exact u.property.2 _ l
    intro i e; rcases Finset.mem_union.mp e with e|e; exact b.right _ e
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp e)
    obtain ⟨_,h,r⟩ := k p; exact r.symm ▸ b.right _ h
  obtain ⟨f,m,h⟩ := isoPt j.toFit
  have a : onPts (src t) u.val := fun _ e => ⟨_,add e⟩
  obtain ⟨x,e⟩ := read_surj _ (valid_act m a u.property.1)
  have r : Aligns t u (read x) := ⟨f,fun p l => by rw [h _ _ (add l)]; exact add l,e.symm⟩
  exact ⟨x,t,r.avail j,sub,j,r⟩

theorem back (b : Board (n+1) w s) (a : Avail w x) :
    ∃ u t, s ⊆ t ∧ Board n w t ∧ Aligns t u (read x) := by
  obtain ⟨g,k,d⟩ := batch b.toFit.back (Finset.mem_image_of_mem Prod.swap b.zero) (read x).pts
  let t := s ∪ ((read x).pts.map fun p => (g p,p)).toFinset
  have sub : s ⊆ t := Finset.subset_union_left
  have add {p} (e : p ∈ (read x).pts) : (g p,p) ∈ t := Finset.mem_union_right _
    (List.mem_toFinset.mpr (List.mem_map_of_mem (f := fun p => (g p,p)) e))
  have j : Board n w t := by
    refine ⟨?_,sub b.zero,?_,?_⟩
    · have swap : Finset.image Prod.swap ((read x).pts.map (fun x => (x,g x))).toFinset =
          ((read x).pts.map (fun p => (g p,p))).toFinset := by
        ext ⟨p,q⟩; simp
      simpa only [Finset.image_union,Finset.image_image,swap,
        show (Prod.swap ∘ Prod.swap : Point × Point → Point × Point) = id from rfl,
        Finset.image_id] using d.back
    · intro i e; rcases Finset.mem_union.mp e with e|e; exact b.left _ e
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp e)
      obtain ⟨_,h,r⟩ := k p; obtain ⟨i,m,rfl⟩ := Finset.mem_image.mp h
      exact congrArg Key.names r |>.trans (b.left _ m)
    intro i e; rcases Finset.mem_union.mp e with e|e; exact b.right _ e
    obtain ⟨p,l,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp e); exact av.mp a p l
  obtain ⟨f,m,h⟩ := isoPt j.toFit.back
  have r {p} (e : p ∈ (read x).pts) : (f p,p) ∈ t := by
    have v : (p,g p) ∈ t.image Prod.swap := Finset.mem_image_of_mem Prod.swap (add e)
    rw [h _ _ v]; exact add e
  have v : onPts (src (t.image Prod.swap)) (read x) := fun _ e => ⟨_,Finset.mem_image_of_mem Prod.swap (r e)⟩
  obtain ⟨u,_,d⟩ := isoPt j.toFit
  refine ⟨⟨_,valid_act m v (read_ok x),?_⟩,t,sub,j,u,?_,?_⟩
  · intro p e; rw [pts_act] at e; obtain ⟨q,l,rfl⟩ := List.mem_map.mp e; exact j.left _ (r l)
  · change ∀ p ∈ (act f (read x)).pts, (p,u p) ∈ t
    rw [pts_act]; intro p e; obtain ⟨q,l,rfl⟩ := List.mem_map.mp e
    rw [d _ _ (r l)]; exact r l
  change act u (act f (read x)) = _; rw [act_act]; exact act_eq fun _ l => d _ _ (r l)
end R5KFairMobilePairs
