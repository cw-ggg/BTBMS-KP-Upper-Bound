import R5KFairBoundary

/-! 在原端点装回反射像。测试直接用原边，九次答辩费在支点下取得。 -/
set_option autoImplicit false
noncomputable section
namespace R5KFairOneTest.Old
open R5KLowerGap R5KWorlds R5KFairCompile R5KFairAudit R5KFairSpan
open R5KLowerRestart.FairRun (X)
open R5KFairLevels (O)
open OmegaY.PTO.Gap Ordinal
open NumF (excludes)
variable {Q P : Declared.Order} {i n : ℕ} {o : OrderD} {w : World} {ρ : Valuation}
  {S : List ℕ} {B : Body} {x : X} {α : O}

theorem prepare {b : ℕ} (lt : b < n) (m : x ∈ w.S) (e : Edge n x w.d.val) (cap : 15 ≤ n) (tail : Stack w x S)
    (c : Core B o ρ Q i 5 w) :
    ∃ v : World, v.d = w.d ∧ v.A = w.A ∧ Lose o ρ v ∧ At B o ρ v true (.num i) ∧
      x ∈ v.S ∧ n ≤ v.L ∧ ∀ {t f}, Future v t x f → Lose o ρ t →
        Core B o ρ Q i 5 t ∧ Cash t (List.replicate 9 b ++ S) := by
  obtain ⟨u,g,k,h,d,a,l⟩ := reflect m e n
  have edge : Edge n u.d.val w.d.val := by rwa [d]
  obtain ⟨r,p,eq,nums,paid⟩ := R5KFairCompile.replicate edge (d.trans_lt (w.below _ m))
    lt (lt.le.trans l) (tail.future h) 9
  have rd : r.d.val = x := (congrArg Subtype.val eq).trans d
  have ra : r.A = w.A := nums.trans a
  let v : World := ⟨w.d,insert x r.S,by
    intro y j
    rcases Finset.mem_insert.mp j with rfl|j
    · exact w.below _ m
    exact ((r.below _ j).trans_eq rd).trans (w.below _ m),w.A,r.L⟩
  have reg : n ≤ v.L := l.trans p.reg
  refine ⟨v,rfl,rfl,c.lose,holds.mpr ⟨x,Finset.mem_insert_self ..,(show 1 ≤ n by omega).trans reg,
    lower e (show 1 ≤ n by omega),fun _ _ z _ => z.nums (member (w:=w) c.lose c.num)⟩,
    Finset.mem_insert_self ..,reg,?_⟩
  intro t f z loss
  have pre {y} (b : y ∈ r.S) : Pre v x y :=
    ⟨Finset.mem_insert_of_mem b,(r.below _ b).trans_eq rd⟩
  have q : Keep r t 14 f :=
    ⟨⟨fun b => z.mem (pre b.1),fun b j => z.mono (pre b.1) (pre j.1),fun b => z.left (pre b.1),
      ra.symm ▸ (show w.A ⊆ t.A from z.nums),z.reg,fun b j => z.inside (pre b.1) (pre j.1)⟩,
      fun b j _ ed => z.terminal (pre b) j (by rwa [← rd])⟩
  have core {y : NumF} (t₀ : At B o ρ w true y) (lo : fee (.num true y) < 14) : At B o ρ t true y :=
    H.carry (t:=.num true y) (H.carry (t:=.num true y) (H.carry t₀ k (lo.trans_le (by omega))) p (lo.trans_le (by omega))) q lo
  refine ⟨⟨loss,le_rfl,core c.num (show 1 < 14 by decide),core c.bad (show 11 < 14 by decide)⟩,?_⟩
  obtain ⟨y,b,j,ed,rest⟩ := paid
  exact ⟨_,whole (z.mem (pre b.1)),j.trans z.reg,z.terminal (pre b.1) j (by rwa [← rd]),
    rest.map q.toPlace b⟩

theorem slice (s : Segment Q P) (m : s.dom i) (cap : 15 ≤ n)
    (no : ¬Charged o n P (s.map i)) (bad : Bad B o ρ Q i (n::S)) :
    ∃ j y, s.dom j ∧ Q.full.lt y j ∧ ¬s.dom y ∧ Bad B o ρ Q y S := by
  obtain ⟨w,c,x,r,_,e,tail⟩ := bad
  obtain ⟨v,d,_,l,num,mx,reg,after⟩ := prepare (show 14 < n by omega) r.1 e cap tail c
  have edge : Edge n x v.d.val := by rwa [d]
  by_contra wrong
  apply no
  refine ⟨s.vals ρ,s.world v,⟨s.lose l,le_rfl,s.numSend m l num,?_⟩,x,mx,edge⟩
  rw [holds]
  refine ⟨x,mx,(show 11 ≤ n by omega).trans reg,lower edge (show 11 ≤ n by omega),?_⟩
  intro V g b lv y neg
  obtain ⟨t,p,k,rfl⟩ := s.back l b lv
  by_cases ymem : ∃ j, s.dom j ∧ s.map j = y
  case neg =>
    refine Segment.forced ?_ lv neg
    intro v' loss num _
    exact ymem (s.out loss (member loss num))
  obtain ⟨j,mj,rfl⟩ := ymem
  let pred := fun r => s.dom r ∧ Q.full.lt r j
  have fail : At B o ρ t false (Segment.reject pred j) :=
    s.pullNeg (a:=Segment.reject pred j) (a':=excludes P (s.map j)) rfl
      (s.excludesSend mj (fun _ h => h)) k neg
  obtain ⟨core,cash⟩ := after p k
  obtain ⟨y',lt,notin,paid⟩ := answer core fail cash
  exact wrong ⟨j,y',mj,lt,fun h => notin ⟨h,lt⟩,paid⟩

theorem gain (floor : Floor o n α) (cap : 15 ≤ n) : Gain o n α := by
  refine ⟨cap,?_⟩
  intro B ρ Q S d earn i bad
  letI := Q.full.wo
  have lo := earn i (bad.extend (by omega) (show 0 < n by omega) 0)
  by_contra! lt
  have small : rank Q i - d < α := by
    apply (isNormal_add_right d).strictMono.lt_iff_lt.mp
    rwa [Ordinal.add_sub_cancel_of_le lo]
  obtain ⟨j,e⟩ := typein_surj Q.full.lt ((Ordinal.sub_le_self _ d).trans_lt (typein_lt_type Q.full.lt i))
  change rank Q j = rank Q i - d at e
  obtain ⟨s,mi,le,dom⟩ := segment i lo e.ge
  have no : ¬Charged o n Q (s.map i) := fun c => small.not_ge ((floor c).trans (le.trans_eq e))
  obtain ⟨z,y,mz,l,nm,t⟩ := slice s mi cap no bad
  exact nm ((dom y).mpr ⟨earn _ t,((typein_lt_typein Q.full.lt).mpr l).le.trans
    ((dom z).mp mz).2⟩)

#print axioms gain
end R5KFairOneTest.Old
