import R5KCriticalGrid
import R5KFixedTestsLaunch

/-! 沿用 R5KCritical.Probe 的五次拆式。每次仅把一张动态票据降到数值档，保留下一张原键及任意尾链。 -/
set_option autoImplicit false
noncomputable section
namespace R5KDynamicGrid
open R5KLowerGap R5KWorlds R5KVarySeed.Game R5KFixedTests R5KCritical BTBMS
open R5KFairCompile (OrderD fee)
open R5KFairSpan (Segment segment)
open R5KLowerRestart.FairRun (X)
open OmegaY.PTO.Gap Ordinal
open NumF (excludes)
variable {Q P : Declared.Order} {i k : ℕ} {p q : Key} {o : OrderD} {w : World} {ρ : Valuation}
  {S : List Key} {B : Body} {x : X} {α : O}

open R5KFairCompile (Tag move fee_move move_comp Inc cheap)
variable {u v : World} {f g : X → X}
theorem chain {q : ℕ} (a : Keep w u q f) {r : ℕ} (b : Keep u v r g) (l : q ≤ r) : Keep w v q (g ∘ f) where
  mem j := b.mem (whole (a.mem j))
  mono j h e := b.mono (whole (a.mem j)) (whole (a.mem h)) (a.mono j h e)
  left j := (b.left (whole (a.mem j))).trans (a.left j)
  nums := a.nums.trans b.nums
  reg := Finset.Subset.trans a.reg b.reg
  inside j h d e := b.inside (whole (a.mem j)) (whole (a.mem h)) (a.reg d) (a.inside j h d e)
  terminal j d t e := b.terminal (a.mem (whole j)) (a.reg d) (t.trans_le (prices.monotone l)) (a.terminal j d t e)

/-- 在原 spend 的两个分支均保留严格下降。 -/
theorem spendBelow (cap : J 16 ≤ p) {s : List Key} {t : Tag} (l : Lose o ρ w) (pay : Cash w (p::s)) (low : fee t < 13) :
    ∃ v f, Down o ρ w v 16 13 f ∧ v.d < w.d ∧ Cash v s ∧
      (H B o ρ v (move f t) ∨ ¬duty B v (H B o ρ v) (move f t)) := by
  obtain ⟨c,m,_,e,tail⟩ := pay
  obtain ⟨v,f,x,a,h,follow⟩ := freshAt m.1 (rungPay e cap) (show 13 < 16 by decide)
  by_cases d : ∀ u g, Future v u x g → Lose o ρ u → duty B u (H B o ρ u) (move g (move f t))
  · refine ⟨v,f,⟨a.toKeep,l.down a.lt.le a.same,a.paid⟩,a.lt,tail.future h,.inl ?_⟩
    rw [holds,fee_move]
    exact ⟨x,a.memx,a.registered _ low.le,lower a.edge low.le,d⟩
  push Not at d
  obtain ⟨u,g,j,lv,bad⟩ := d
  obtain ⟨p,k⟩ := a.follow j
  rw [move_comp] at bad
  exact ⟨u,_,⟨p,lv,k⟩,j.lt.trans a.lt,tail.future (follow j),.inr bad⟩


def Road (o : OrderD) (ρ : Valuation) (w : World) (p : Key) (S : List Key) (v : World) (k : ℕ) :=
  (∃ f, Keep w v 16 f) ∧ v.d < w.d ∧ Lose o ρ v ∧ Cash v (List.replicate (k+1) p ++ S)

theorem take {a : NumF} {b : Bool} (cap : J 16 ≤ p) (road : Road o ρ w p S v (k+1)) (low : fee (.num b a) < 13) :
    ∃ u, (game B o 5).Next (Inc o) ρ v u 3 ∧ Road o ρ w p S u k ∧
      (H B o ρ u (Tag.num b a) ∨ ¬duty B u (H B o ρ u) (Tag.num b a)) := by
  obtain ⟨⟨f,h⟩,l,loss,c⟩ := road
  rw [List.replicate_succ,List.cons_append] at c
  obtain ⟨y,g,d,lt,p,e⟩ := spendBelow cap (t:=.num b a) (B:=B) loss c low
  have py : Pay y 16 := by
    have s := p
    rw [List.replicate_succ,List.cons_append] at s
    obtain ⟨x,m,_,z,_⟩ := s
    exact ⟨x,m.1,rungPay z cap⟩
  refine ⟨y,⟨d.lose,py,d.nums,fun {s y} h' a' =>
    H.carry (t:=.num s y) h' d.toKeep ((cheap (t:=.num s y) (L:=5) a' 0).trans_le (show 13 ≤ 16 by decide))⟩,
    ⟨⟨_,chain h d.toKeep le_rfl⟩,lt.trans l,d.lose,p⟩,?_⟩
  exact e

theorem failAt {a : NumF} (cap : J 16 ≤ p) (r : Road o ρ w p S v (k+1))
    (h : At B o ρ v false a) (small : a.depth ≤ 5) :
    ∃ u, (game B o 5).Next (Inc o) ρ v u 3 ∧ Road o ρ w p S u k ∧ ¬duty B u (H B o ρ u) (.num true a) := by
  obtain ⟨y,d,p,e|e⟩ := take (b:=true) (a:=a) (B:=B) cap r (cheap (L:=5) (t:=.num true a) small 0)
  · exact (conflict (t:=.num true a) d.lose e (d.keep h small)).elim
  exact ⟨y,d,p,e⟩

theorem probeAt (B : Body) (cap : J 16 ≤ p) : Probe (game B o 5) o ρ (Road o ρ w p S) where
  play := rules B o le_rfl
  truth := by intro u p l h a; exact Map.forced (a:=.test p) (fun _ => a) l h
  imp := by
    intro v k a b r h d
    obtain ⟨u,g,p,e⟩ := failAt (B:=B) cap r h d
    change ¬(At B o ρ u true a → ¬At B o ρ u false b) at e
    push Not at e
    exact ⟨u,g,p,e⟩
  all := by
    intro v k n a r h d
    obtain ⟨u,g,p,e⟩ := failAt (B:=B) (a:=.all n a) cap r h d
    change ¬∀ y, ¬At B o ρ u false (a y) at e
    push Not at e
    exact ⟨u,g,p,e⟩
  decide := by
    intro v k a r d
    obtain ⟨u,g,p,e|e⟩ := take (a:=a) (b:=false) (B:=B) cap r (cheap (L:=5) (t:=.num false a) d 0)
    · exact ⟨u,g,p,.inl e⟩
    exact ⟨u,g,p,.inr (not_not.mp e)⟩

/-- 在原支点下装入六张低价票据。前五张供探测，末张留给下一次格点试验。 -/
theorem prepare (lt : p < q) (m : x ∈ w.S) (e : Paid q x w.d.val) (cap : J 16 ≤ p)
    (leg : Legal p) (tail : Stack w x S) (c : Core B o ρ Q i 5 w) :
    ∃ v : World, v.d = w.d ∧ v.A = w.A ∧ Lose o ρ v ∧ At B o ρ v true (.num i) ∧
      x ∈ v.S ∧ (∀ j ≤ 16, J j ∈ v.L) ∧ ∀ {t f}, Future v t x f → Lose o ρ t →
        Road o ρ w p S t 5 := by
  obtain ⟨u,g,k,h,d,a,l⟩ := reflect m e (cap.trans lt.le) (insert p (fees 16))
  have edge : Paid q u.d.val w.d.val := by rwa [d]
  obtain ⟨r,b,eq,nums,paid⟩ := R5KVarySeed.Game.replicate edge (d.trans_lt (w.below _ m))
    lt leg (l (Finset.mem_insert_self ..)) (tail.future h) 6
  have rd : r.d.val = x := (congrArg Subtype.val eq).trans d
  have ra : r.A = w.A := nums.trans a
  let v : World := ⟨w.d,insert x r.S,by
    intro y j
    rcases Finset.mem_insert.mp j with rfl|j
    · exact w.below _ m
    exact ((r.below _ j).trans_eq rd).trans (w.below _ m),w.A,r.L⟩
  have reg : ∀ j ≤ 16, J j ∈ v.L := fun _ le => b.reg (l (Finset.mem_insert_of_mem (fee_mem le)))
  refine ⟨v,rfl,rfl,c.lose,holds.mpr ⟨x,Finset.mem_insert_self ..,reg 1 (by omega),
    rungPay e ((prices.monotone (show 1 ≤ 16 by decide)).trans (cap.trans lt.le)),fun _ _ z _ => z.nums (member (w:=w) c.lose c.num)⟩,
    Finset.mem_insert_self ..,reg,?_⟩
  intro t f z loss
  have pre {y} (b : y ∈ r.S) : Pre v x y :=
    ⟨Finset.mem_insert_of_mem b,(r.below _ b).trans_eq rd⟩
  have kt : Keep r t 16 f :=
    ⟨⟨fun b => z.mem (pre b.1),fun b j => z.mono (pre b.1) (pre j.1),fun b => z.left (pre b.1),
      ra.symm ▸ (show w.A ⊆ t.A from z.nums),z.reg,fun b j => z.inside (pre b.1) (pre j.1)⟩,
      fun b j _ ed => z.terminal (pre b) j (by rwa [← rd])⟩
  have kp : Keep u r 16 id := ⟨b.toPlace,fun _ _ _ ed => by rw [eq]; exact ed⟩
  have kw : Keep w u 16 g := k
  refine ⟨⟨_,chain (chain kw kp le_rfl) kt le_rfl⟩,?_,loss,?_⟩
  · exact (show t.d.val ≤ x from z.short).trans_lt (w.below _ m)
  obtain ⟨y,b,j,ed,rest⟩ := paid
  exact ⟨_,whole (z.mem (pre b.1)),z.reg j,z.terminal (pre b.1) j (by rwa [← rd]),
    rest.map kt.toPlace b⟩


/-- 登记新首数时保留原尾链。 -/
theorem registered {y : ℕ} (r : Road o ρ w p S v 0) (a : First o ρ Q v.d y)
    (c : Core B o ρ Q i 5 w) : Road o ρ w p S (add v y) 0 ∧ Core B o ρ Q y 5 (add v y) := by
  obtain ⟨⟨f,g⟩,lt,l,h⟩ := r
  let u := add v y
  have loss : Lose o ρ u := by
    intro j b
    rcases Finset.mem_insert.mp b with rfl|t
    · exact a.1
    exact l j t
  have k := chain g (addKeep v y 16) le_rfl
  have bad : At B o ρ u true (NumF.noneLeast Q) := H.carry c.bad k (show 11 < 16 by decide)
  have num : At B o ρ u true (.num i) := H.carry c.num k (show 1 < 16 by decide)
  obtain ⟨x,m,j,e,_⟩ := holds.mp num
  refine ⟨⟨⟨_,k⟩,lt,loss,?_⟩,loss,le_rfl,holds.mpr
    ⟨x,m,j,e,fun _ _ t _ => t.nums (Finset.mem_insert_self ..)⟩,bad⟩
  obtain ⟨x,m,j,e,rest⟩ := h
  exact ⟨x,m,j,e,rest.map (addKeep v y 16).toPlace m⟩

/-- 保持原支点与原收费的压缩，或在原估值下获得一个遗漏的真实首数。 -/
theorem inspect (lt : p < q) (cap : J 16 ≤ p) (leg : Legal p) (c : Core B o ρ Q i 5 w)
    (r : x ∈ w.S) (e : Paid q x w.d.val) (tail : Stack w x S) (s : Map Q Q) (m : s.dom i) :
    (∃ v, v.d = w.d ∧ v.A = w.A ∧ x ∈ v.S ∧ Core B o (s.vals ρ) Q (s.map i) 5 (s.world v)) ∨
    ∃ j y u, s.dom j ∧ Q.full.lt y j ∧ ¬s.dom y ∧ Road o ρ w p S u 0 ∧ First o ρ Q u.d y ∧
      At B o ρ u true (Segment.first (fun r => s.dom r ∧ Q.full.lt r j)) := by
  apply or_iff_not_imp_right.mpr
  intro wrong
  obtain ⟨v,d,a,l,num,mx,reg,after⟩ := prepare lt r e cap leg tail c
  have edge : Paid q x v.d.val := by rwa [d]
  refine ⟨v,d,a,mx,s.lose l,le_rfl,s.numSend m l num,?_⟩
  rw [holds]
  refine ⟨x,mx,reg 11 (by decide),rungPay edge ((prices.monotone (show 11 ≤ 16 by decide)).trans
    (cap.trans lt.le)),?_⟩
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
    (H.carry c.bad j' (show 11 < 16 by decide)) fail
  exact wrong ⟨j,y,u,mj,b,fun a => g ⟨a,b⟩,ty,fst,tag⟩

#print axioms inspect
end R5KDynamicGrid
