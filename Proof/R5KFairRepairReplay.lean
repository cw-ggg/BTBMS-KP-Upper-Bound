import R5KFairRepairMatch
set_option autoImplicit false
noncomputable section
namespace R5KFairRepair
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobilePairs R5KFairCutTrace
open R5KFairMobile (Point Pairs om)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairAudit R5KFairSimultaneous
open R5KFairMobilePairs.Raw
open R5KFairSelect (Actual)
open R5KFairEscape (Cap)
variable {η ξ : ℕ → U} {p : Formula} {n i m L : ℕ} {s : Site} {F : Set Formula}
  {Q : Declared.Order} {o : OrderD} {ρ : Valuation} {v w u : World}
  {α : Type} {a c : α} {Γ : List (N α)} {σ : α → U} {r : List Bool}
  {d : Tree F false true [goal Q]} {δ : ℕ → Obj}

theorem depth {t : Tree F a c Γ} (j : Path s η t r σ) (b : Cap n Γ) (k : t.cuts ≤ n) :
    size s.2 ≤ n := by
  induction t generalizing r
  all_goals try solve | simp [R5KFairCutTrace.Path] at j
  all_goals rw [R5KFairCutTrace.Path] at j
  case source =>
    obtain ⟨_,rfl,_,rfl,_⟩ := j
    simpa only [R5KFairMobile.depth_tr] using b _ List.mem_cons_self
  case weak sub _ ih => exact ih j.2 (fun _ m => b _ (sub m)) k
  all_goals try
    rename_i ih jh
    rw [Tree.cuts] at k
    rcases j.2 with h|h
    · apply ih h _ (by omega)
      intro A m; rcases List.mem_cons.mp m with rfl|m
      · first | (have h' := b _ List.mem_cons_self; rw [N.depth] at h'; omega) | omega
      first | exact b _ (List.mem_cons_of_mem _ m) | exact b _ m
    apply jh h _ (by omega)
    intro A m; rcases List.mem_cons.mp m with rfl|m
    · first | (have h' := b _ List.mem_cons_self; rw [N.depth] at h'; omega) | (rw [N.depth_dual]; omega)
    first | exact b _ (List.mem_cons_of_mem _ m) | exact b _ m
  case all _ ih =>
    obtain ⟨_,h⟩ := j.2
    apply ih h _ k
    intro A m; rcases List.mem_cons.mp m with rfl|m
    · have h' := b _ List.mem_cons_self; rw [N.depth] at h'; omega
    obtain ⟨D,g,rfl⟩ := List.mem_map.mp m
    rw [N.depth_map]; exact b _ (List.mem_cons_of_mem _ g)
  all_goals
    rename_i ih
    apply ih j.2 _ k
    intro A m; rcases List.mem_cons.mp m with rfl|m
    · have h' := b _ List.mem_cons_self; rw [N.depth] at h'
      first | omega | (rw [N.inst,N.depth_map]; omega)
    exact b _ (List.mem_cons_of_mem _ m)

theorem depth_sep (p : Formula) : size p + 3 ≤ size (sep p) := by
  simp only [sep,Source.sep,Val.Bounded.every,Thin.bounded,Formula.imp,R5KFairMobile.szNeg,
    R5KFairMobile.szAnd,R5KFairMobile.szEx]
  omega

theorem run (j : Scene o ρ Q i L m v) (ht : d.height+1 < m) (cut : d.cuts < m)
    (h : Path s η d [] init) : Actual body o ρ Q d i L v s (out η) := by
  have b := j.same.width
  unfold R5KFairCompile.width at b
  exact replay j.diagram (j.same.common.2 body) h (by omega) (by omega)
    (j.same.common.1.lower (by unfold bank fuel; omega))

/-- Preserve a prescribed guard and the entire subset of old objects,
without increasing the matching depth required by the tree. -/
theorem compress_guard (h : Path s η d [] init) (l : AllLink n u η δ)
    (cap : (goal Q).depth ≤ n) (cut : d.cuts ≤ n) (eq : s.2 = sep p) (mat : Matrix true p)
    {x : U} (g : Guard η p x) : ∃ ξ y b, Path s ξ d [] init ∧ AllLink n u ξ δ ∧ Match n b ∧
      (∀ i, Recode n b (η i) (ξ i)) ∧ Recode n b x y ∧ basics η p = basics ξ p ∧
      (OldHard (picked η p) ↔ OldHard (picked ξ p)) ∧ Guard ξ p y := by
  have c : Cap n [goal Q] := by simpa [Cap] using cap
  have small := depth h c cut
  rw [eq] at small
  have len := (depth_sep p).trans small
  obtain ⟨t,f⟩ := h.transport c cut
  obtain ⟨b,a,k⟩ := bundle n (x::t)
  obtain ⟨y,r⟩ := k x List.mem_cons_self
  obtain ⟨ξ,j,q⟩ := f b a (fun _ m => k _ (List.mem_cons_of_mem _ m)) init (by
    intro i; refine ⟨⟨id,?_,act_eq fun _ _ => rfl⟩,?_⟩ <;> intro p m <;> cases i <;> cases m)
  have e := basic_eq mat a (by omega) (fun i => (q i).1)
  exact ⟨ξ,y,b,j,link_back a q l,a,q,r,e,old_eq e,transfer mat a (by omega) (fun i => (q i).1) r.1 g⟩

/-- Two static readings of a single moving code have a common matching. -/
theorem compare_links (l : AllLink n u η δ) (r : AllLink n u ξ δ) :
    ∃ t, Match n t ∧ ∀ i, Carries t (η i) (ξ i) := by
  classical
  obtain ⟨b,j,g⟩ := l.align
  obtain ⟨c,k,f⟩ := r.align
  let t : Pairs := ((b ×ˢ c).filter fun i => i.1.2 = i.2.2).image fun i => (i.1.1,i.2.1)
  have add {p q z : Point} (e : (p,z) ∈ b) (a : (q,z) ∈ c) : (p,q) ∈ t :=
    Finset.mem_image.mpr ⟨((p,z),(q,z)),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨e,a⟩,rfl⟩,rfl⟩
  have data {i} (e : i ∈ t) : ∃ z, (i.1,z) ∈ b ∧ (i.2,z) ∈ c := by
    obtain ⟨⟨⟨p,q⟩,⟨v,z⟩⟩,a,rfl⟩ := Finset.mem_image.mp e
    obtain ⟨a,d⟩ := Finset.mem_filter.mp a
    change q = z at d; subst q; exact ⟨_,Finset.mem_product.mp a⟩
  refine ⟨t,⟨⟨?_,?_⟩,add j.zero k.zero,?_,?_⟩,?_⟩
  · intro i e a d; obtain ⟨_,x,y⟩ := data e
    exact (j.low _ x a d).trans (k.low _ y a d).symm
  · intro i e a d; obtain ⟨_,x,y⟩ := data e; obtain ⟨_,z,p⟩ := data d
    exact (j.highLt _ x _ z).trans (k.highLt _ y _ p).symm
  · intro i e; obtain ⟨p,x,_⟩ := data e; exact j.left (i.1,p) x
  · intro i e; obtain ⟨p,_,y⟩ := data e; exact k.left (i.2,p) y
  intro i
  obtain ⟨h,_,inv⟩ := isoPt k.toFit.back
  obtain ⟨a,m,e⟩ := g i
  obtain ⟨d,l,w⟩ := f i
  have inv' (p) (v : p ∈ (ξ i).val.pts) : h (d p) = p :=
    inv _ _ (Finset.mem_image_of_mem Prod.swap (l p v))
  refine ⟨h ∘ a,?_,by rw [← act_act,e,← w,act_act]; exact act_eq inv'⟩
  intro p v
  have mem : a p ∈ (act d (ξ i).val).pts := by rw [w,← e,pts_act]; exact List.mem_map_of_mem v
  rw [pts_act] at mem
  obtain ⟨q,r,bq⟩ := List.mem_map.mp mem
  apply add (m p v)
  rw [comp_apply,← bq,inv' _ r]; exact l q r

/-- A single reference guard before choosing any requested compression depth. -/
theorem window (z : Visit body o ρ Q i L d R5KFairCompile.initial w)
    (h : History body o ρ Q i L u s δ d [] R5KFairCompile.initial w) :
    ∃ p η x, s.2 = sep p ∧ Matrix true p ∧ ¬p.free false 2 ∧ Path s η d [] init ∧ Guard η p x ∧
      ∀ n, (goal Q).depth ≤ n → d.cuts ≤ n →
        ∃ ξ y b, Path s ξ d [] init ∧ AllLink n u ξ δ ∧ (∀ i, Tiny (n+1) (ξ i)) ∧
          Match (size p+2) b ∧ (∀ i, Carries b (η i) (ξ i)) ∧ Carries b x y ∧
          basics η p = basics ξ p ∧ (OldHard (picked η p) ↔ OldHard (picked ξ p)) ∧
          Guard ξ p y ∧ Tiny (n+1) y ∧
          ∀ {o' ρ' i' L' m' v'}, Scene o' ρ' Q i' L' m' v' → d.height+1 < m' → d.cuts < m' →
            Actual body o' ρ' Q d i' L' v' s (out ξ) := by
  let k := max (goal Q).depth d.cuts
  obtain ⟨η,l,path,⟨p,eq,mat,fr,_,gap⟩,_⟩ := R5KFairCutTrace.every z h k
  obtain ⟨x,g⟩ := guard_iff.mp (missing_iff.mpr gap)
  refine ⟨p,η,x,eq,mat,fr,path,g,?_⟩
  intro n cap cut
  obtain ⟨τ,r,a,_⟩ := R5KFairCutTrace.every z h n
  obtain ⟨ξ,q,t,tiny⟩ := compress a r cap cut
  have sm : size (sep p) ≤ k := by
    rw [← eq]; exact depth path (by simp [Cap,k]) (le_max_right ..)
  obtain ⟨b,j,hit⟩ := compare_links l (t.next (max_le cap cut))
  obtain ⟨c,y,sub,f,v,_⟩ := (j.lower ((depth_sep p).trans sm)).extend x
  have all (i) := (hit i).sub sub
  have bq := basic_eq mat f (by omega) all
  have gy := transfer mat f le_rfl all v g
  exact ⟨ξ,y,c,q,t,tiny,f,all,v,bq,old_eq bq,gy,(tiny 1).mem gy.1,fun j ht e => run j ht e q⟩

end R5KFairRepair
