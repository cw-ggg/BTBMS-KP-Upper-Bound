import R5KCriticalProbe

/-! 逐步保留原世界的放置、严格降端点、余款和首数。 -/
set_option autoImplicit false
noncomputable section
namespace R5KCritical.Keys
open R5KLowerGap R5KWorlds R5KFairLevels R5KFairCheckpoint BTBMS
open R5KFairCompile (OrderD Edge lower fee)
open R5KFairSpan (Segment segment)
open R5KFairBoundary (Floor)
open R5KLowerRestart.FairRun (X)
open R5KFairLevels (O)
open OmegaY.PTO.Gap Ordinal
open NumF (excludes)
variable {Q P : Declared.Order} {i n q k N : ℕ} {o : OrderD} {w : World} {ρ : Valuation}
  {S : List Key} {B : Body} {x : X} {α : O}

open R5KFairCompile (Tag move fee_move move_comp Inc cheap)
variable {u v : World} {f g : X → X}
theorem chain (a : Keep w u q f) {r : ℕ} (b : Keep u v r g) (l : q ≤ r) : Keep w v q (g ∘ f) where
  mem j := b.mem (whole (a.mem j))
  mono j h e := b.mono (whole (a.mem j)) (whole (a.mem h)) (a.mono j h e)
  left j := (b.left (whole (a.mem j))).trans (a.left j)
  nums := a.nums.trans b.nums
  reg := Finset.Subset.trans a.reg b.reg
  inside j h d e := b.inside (whole (a.mem j)) (whole (a.mem h)) (a.reg d) (a.inside j h d e)
  terminal j d t e := b.terminal (a.mem (whole j)) (a.reg d) (t.trans_le (prices.monotone l)) (a.terminal j d t e)

theorem reduceKeep {r : ℕ} (a : Keep w u q f) (l : r ≤ q) : Keep w u r f :=
  ⟨a.toPlace,fun j d t => a.terminal j d (t.trans_le (prices.monotone l))⟩


/-- 在原 spend 的两个分支均保留严格下降。 -/
theorem spendBelow {r : ℕ} {s : List Key} {t : Tag} (l : Lose o ρ w) (pay : Cash w (J q::s)) (lt : r < q) (low : fee t < r) :
    ∃ v f, Down o ρ w v q r f ∧ v.d < w.d ∧ Cash v s ∧
      (H B o ρ v (move f t) ∨ ¬duty B v (H B o ρ v) (move f t)) := by
  obtain ⟨c,m,_,e,tail⟩ := pay
  obtain ⟨v,f,x,a,h,follow⟩ := freshAt m.1 e lt
  by_cases d : ∀ u g, Future v u x g → Lose o ρ u → duty B u (H B o ρ u) (move g (move f t))
  · refine ⟨v,f,⟨a.toKeep,l.down a.lt.le a.same,a.paid⟩,a.lt,tail.future h,.inl ?_⟩
    rw [holds,fee_move]
    exact ⟨x,a.memx,a.registered _ low.le,lower a.edge low.le,d⟩
  push Not at d
  obtain ⟨u,g,j,lv,bad⟩ := d
  obtain ⟨p,k⟩ := a.follow j
  rw [move_comp] at bad
  exact ⟨u,_,⟨p,lv,k⟩,j.lt.trans a.lt,tail.future (follow j),.inr bad⟩


def Road (o : OrderD) (ρ : Valuation) (w : World) (q N : ℕ) (v : World) (k : ℕ) :=
  (∃ f, Keep w v q f) ∧ v.d < w.d ∧ Lose o ρ v ∧ Cash v (List.replicate (k+(N+1)) (J q))

theorem take {a : NumF} {b : Bool} (cap : 16 ≤ q) (road : Road o ρ w q N v (k+1)) (low : fee (.num b a) < 13) :
    ∃ u, (game B o 5).Next (Inc o) ρ v u 3 ∧ Road o ρ w q N u k ∧
      (H B o ρ u (Tag.num b a) ∨ ¬duty B u (H B o ρ u) (Tag.num b a)) := by
  obtain ⟨⟨f,h⟩,l,loss,c⟩ := road
  rw [Nat.succ_add,List.replicate_succ] at c
  obtain ⟨y,g,d,lt,p,e⟩ := spendBelow (t:=.num b a) (B:=B) loss c (by omega) low
  have py : Pay y q := by
    have s := p
    rw [show k+(N+1)=k+N+1 by omega,List.replicate_succ] at s
    obtain ⟨x,m,_,z,_⟩ := s
    exact ⟨x,m.1,z⟩
  refine ⟨y,⟨d.lose,py.lower (show 16 ≤ q from cap),d.nums,fun {s y} h' a' =>
    H.carry (t:=.num s y) h' d.toKeep ((cheap (t:=.num s y) (L:=5) a' 0).trans_le (show 13 ≤ q by omega))⟩,
    ⟨⟨_,chain h d.toKeep le_rfl⟩,lt.trans l,d.lose,p⟩,?_⟩
  exact e

theorem fail {a : NumF} (cap : 16 ≤ q) (r : Road o ρ w q N v (k+1))
    (h : At B o ρ v false a) (small : a.depth ≤ 5) :
    ∃ u, (game B o 5).Next (Inc o) ρ v u 3 ∧ Road o ρ w q N u k ∧ ¬duty B u (H B o ρ u) (.num true a) := by
  obtain ⟨y,d,p,e|e⟩ := take (b:=true) (a:=a) (B:=B) cap r (cheap (L:=5) (t:=.num true a) small 0)
  · exact (conflict (t:=.num true a) d.lose e (d.keep h small)).elim
  exact ⟨y,d,p,e⟩

theorem probeAt (B : Body) (cap : 16 ≤ q) : Probe (game B o 5) o ρ (Road o ρ w q N) where
  play := rules B o le_rfl
  truth := by intro u p l h a; exact Map.forced (a:=.test p) (fun _ => a) l h
  imp := by
    intro v k a b r h d
    obtain ⟨u,g,p,e⟩ := fail (B:=B) cap r h d
    change ¬(At B o ρ u true a → ¬At B o ρ u false b) at e
    push Not at e
    exact ⟨u,g,p,e⟩
  all := by
    intro v k n a r h d
    obtain ⟨u,g,p,e⟩ := fail (B:=B) (a:=.all n a) cap r h d
    change ¬∀ y, ¬At B o ρ u false (a y) at e
    push Not at e
    exact ⟨u,g,p,e⟩
  decide := by
    intro v k a r d
    obtain ⟨u,g,p,e|e⟩ := take (a:=a) (b:=false) (B:=B) cap r (cheap (L:=5) (t:=.num false a) d 0)
    · exact ⟨u,g,p,.inl e⟩
    exact ⟨u,g,p,.inr (not_not.mp e)⟩

/-- 从原边在支点以下预置任意余量。后继仍有原名单到整份新名单的放置。 -/
theorem prepare (N : ℕ) (lt : q < n) (m : x ∈ w.S) (e : Edge n x w.d.val) (cap : 16 ≤ q)
    (c : Core B o ρ Q i 5 w) :
    ∃ v : World, v.d = w.d ∧ v.A = w.A ∧ Lose o ρ v ∧ At B o ρ v true (.num i) ∧
      x ∈ v.S ∧ (∀ j ≤ n, J j ∈ v.L) ∧ ∀ {t f}, Future v t x f → Lose o ρ t →
        Road o ρ w q N t 5 := by
  have tail : Stack w x [] := trivial
  obtain ⟨u,g,k,h,d,a,l⟩ := reflect (q:=q) m e (prices.monotone (by omega)) (fees n)
  have edge : Edge n u.d.val w.d.val := by rwa [d]
  obtain ⟨r,p,eq,nums,paid⟩ := R5KFairLevels.replicate edge (d.trans_lt (w.below _ m))
    (prices lt) (lower edge lt.le) (l (fee_mem lt.le)) (tail.future h) (5+(N+1))
  rw [List.append_nil] at paid
  have rd : r.d.val = x := (congrArg Subtype.val eq).trans d
  have ra : r.A = w.A := nums.trans a
  let v : World := ⟨w.d,insert x r.S,by
    intro y j
    rcases Finset.mem_insert.mp j with rfl|j
    · exact w.below _ m
    exact ((r.below _ j).trans_eq rd).trans (w.below _ m),w.A,r.L⟩
  have reg : ∀ j ≤ n, J j ∈ v.L := fun _ le => p.reg (l (fee_mem le))
  refine ⟨v,rfl,rfl,c.lose,holds.mpr ⟨x,Finset.mem_insert_self ..,reg 1 (by omega),
    lower e (show 1 ≤ n by omega),fun _ _ z _ => z.nums (member (w:=w) c.lose c.num)⟩,
    Finset.mem_insert_self ..,reg,?_⟩
  intro t f z loss
  have pre {y} (b : y ∈ r.S) : Pre v x y :=
    ⟨Finset.mem_insert_of_mem b,(r.below _ b).trans_eq rd⟩
  have kt : Keep r t q f :=
    ⟨⟨fun b => z.mem (pre b.1),fun b j => z.mono (pre b.1) (pre j.1),fun b => z.left (pre b.1),
      ra.symm ▸ (show w.A ⊆ t.A from z.nums),z.reg,fun b j => z.inside (pre b.1) (pre j.1)⟩,
      fun b j _ ed => z.terminal (pre b) j (by rwa [← rd])⟩
  have kp : Keep u r q id := ⟨p.toPlace,fun _ _ _ ed => by rw [eq]; exact ed⟩
  have kw : Keep w u q g := k
  refine ⟨⟨_,chain (chain kw kp le_rfl) kt le_rfl⟩,?_,loss,?_⟩
  · exact (show t.d.val ≤ x from z.short).trans_lt (w.below _ m)
  obtain ⟨y,b,j,ed,rest⟩ := paid
  exact ⟨_,whole (z.mem (pre b.1)),z.reg j,z.terminal (pre b.1) j (by rwa [← rd]),
    rest.map kt.toPlace b⟩


/-- 同一原估值上，首数在新世界中实际登记，付款足以继续处理指定任务数。 -/
def Branch (B : Body) (o : OrderD) (ρ : Valuation) (Q : Declared.Order)
    (w : World) (q N y : ℕ) := ∃ v, Road o ρ w q N v 0 ∧ First o ρ Q v.d y ∧ Core B o ρ Q y 5 v

theorem registered {y : ℕ} (r : Road o ρ w q N v 0) (a : First o ρ Q v.d y)
    (c : Core B o ρ Q i 5 w) (cap : 16 ≤ q) : Road o ρ w q N (add v y) 0 ∧ Core B o ρ Q y 5 (add v y) := by
  obtain ⟨⟨f,g⟩,lt,l,h⟩ := r
  let u := add v y
  have loss : Lose o ρ u := by
    intro j b
    rcases Finset.mem_insert.mp b with rfl|t
    · exact a.1
    exact l j t
  have k := chain g (addKeep v y q) le_rfl
  have bad : At B o ρ u true (NumF.noneLeast Q) := H.carry c.bad k (show 11 < q by omega)
  have num : At B o ρ u true (.num i) := H.carry c.num k (show 1 < q by omega)
  obtain ⟨x,m,j,e,_⟩ := holds.mp num
  refine ⟨⟨⟨_,k⟩,lt,loss,?_⟩,loss,le_rfl,holds.mpr
    ⟨x,m,j,e,fun _ _ t _ => t.nums (Finset.mem_insert_self ..)⟩,bad⟩
  rw [Nat.zero_add,List.replicate_succ] at h ⊢
  obtain ⟨x,m,j,e,rest⟩ := h
  exact ⟨x,m,j,e,rest.map (addKeep v y q).toPlace m⟩

/-- 把有资格但未入抽样的首数连同否定挑战所要求的排除标签一并保留。 -/
theorem breach (N : ℕ) (lt : q < n) (cap : 16 ≤ q) (c : Core B o ρ Q i 5 w)
    (p : Pay w n) (floor : R5KFairBoundary.Floor o n α) (s : Segment Q Q) (m : s.dom i)
    (small : rank Q (s.map i) < α) :
    ∃ j y u, s.dom j ∧ Q.full.lt y j ∧ ¬s.dom y ∧ Road o ρ w q N u 0 ∧ First o ρ Q u.d y ∧
      At B o ρ u true (Segment.first (fun r => s.dom r ∧ Q.full.lt r j)) := by
  by_contra wrong
  change Map Q Q at s
  obtain ⟨x,r,e⟩ := p
  obtain ⟨v,d,_,l,num,mx,reg,after⟩ := prepare N lt r e cap c
  have edge : Edge n x v.d.val := by rwa [d]
  apply small.not_ge
  apply floor
  refine ⟨B,s.vals ρ,s.world v,⟨s.lose l,le_rfl,s.numSend m l num,?_⟩,x,mx,edge⟩
  rw [holds]
  refine ⟨x,mx,reg 11 (by omega),lower edge (show 11 ≤ n by omega),?_⟩
  intro V g b lv y neg
  obtain ⟨t,p,k,rfl⟩ := s.back l b lv
  by_cases ymem : ∃ j, s.dom j ∧ s.map j = y
  case neg =>
    refine Map.forced ?_ lv neg
    intro v' loss num _
    exact ymem (s.out loss (member loss num))
  obtain ⟨j,mj,rfl⟩ := ymem
  let pred := fun r => s.dom r ∧ Q.full.lt r j
  have fail : At B o ρ t false (Segment.reject pred j) :=
    s.pullNeg (a:=Segment.reject pred j) (a':=excludes Q (s.map j)) rfl
      (s.excludesSend mj (fun _ h => h)) k neg
  have road := after p k
  obtain ⟨_,j'⟩ := road.1
  obtain ⟨u,y,ty,fst,b,g,tag⟩ := probe (Q:=Q) (j:=j) (T:=pred) (probeAt _ cap) road
    (H.carry c.bad j' (show 11 < q by omega)) fail
  exact wrong ⟨j,y,u,mj,b,fun a => g ⟨a,b⟩,ty,fst,tag⟩

/-- 只要所有付款点都有下界，任意一份原核心都有同样长的、严格下降一档的分支列。 -/
theorem fan (N : ℕ) (lt : q < n) (cap : 16 ≤ q) (c : Core B o ρ Q i 5 w)
    (p : Pay w n) (floor : R5KFairBoundary.Floor o n α) :
    Spread Q i α (Branch B o ρ Q w q N) := by
  apply spread
  intro s m last covers
  by_contra! low
  obtain ⟨j,y,_,mj,b,g,ty,fst,_⟩ := breach N lt cap c p floor s m low
  letI := Q.full.wo
  have yi := (typein_lt_typein Q.full.lt).mp (((typein_lt_typein _).mpr b).trans_le (last _ mj))
  obtain ⟨r,h⟩ := registered ty fst c cap
  exact g (covers y yi ⟨_,r,fst,h⟩)

end R5KCritical.Keys
