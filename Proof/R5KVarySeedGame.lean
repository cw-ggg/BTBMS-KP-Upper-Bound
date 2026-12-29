import R5KVarySeedFrame

/-! Numerical rules adapted from FairCompile.Holds and Arena. Numeric fees,
syntax and initial payments are unchanged. The finite internal register
also protects the actual extra keys through arbitrary future moves. -/
set_option autoImplicit false
noncomputable section
namespace R5KVarySeed.Game
open R5KLowerGap R5KWorlds
open R5KLowerRestart.FairRun (graph X)
open R5KFairCompile (D OrderD Inc bank Obj Tag move flip positive depth fee
  fee_move move_comp pos_move pos_flip move_flip depth_flip cheap child)
open R5KFairCompile.Tag

def Avail (w : World) (u : Obj) := ∀ x ∈ u.2, x ∈ w.S
abbrev Body := World → (Tag → Prop) → Obj → Obj → Prop

def duty (B : Body) (v : World) (h : Tag → Prop) (t : Tag) : Prop :=
  if positive t then match t with
    | num _ (.test p) => p
    | num _ (.num i) => i ∈ v.A
    | num _ (.imp a b) => h (num true a) → ¬h (num false b)
    | num _ (.all _ A) => ∀ i, ¬h (num false (A i))
    | src (.atom _ eq x y) => if eq then x = y else B v h x y
    | src (.bin _ a b) => ¬h (src a.dual) ∧ ¬h (src b.dual)
    | src (.quant _ p) => ∀ u, Avail v u → ¬h (src (p.inst u).dual)
  else ¬h (flip t)

def step (B : Body) (o : OrderD) (ρ : Valuation) (w : World)
    (h : (v : World) → v.d < w.d → Tag → Prop) (t : Tag) :=
  ∃ x ∈ w.S, J (fee t) ∈ w.L ∧ Edge (fee t) x w.d.val ∧
    ∀ (v : World) f (j : Future w v x f), Lose o ρ v → duty B v (h v j.lt) (move f t)

noncomputable def H (B : Body) (o : OrderD) (ρ : Valuation) : World → Tag → Prop :=
  (o.wf.onFun (f := World.d)).fix (C := fun _ => Tag → Prop) (step B o ρ)

variable {w v : World} {q r : ℕ} {f : X → X} {o : OrderD} {ρ : Valuation} {B : Body} {t : Tag}

theorem holds : H B o ρ w t ↔ ∃ x ∈ w.S, J (fee t) ∈ w.L ∧ Edge (fee t) x w.d.val ∧
    ∀ (v : World) f, Future w v x f → Lose o ρ v → duty B v (H B o ρ v) (move f t) := by
  unfold H
  rw [WellFounded.fix_eq]; rfl

theorem H.carry (h : H B o ρ w t) (p : Keep w v q f) (l : fee t < q) :
    H B o ρ v (move f t) := by
  obtain ⟨x,m,j,e,d⟩ := holds.mp h
  rw [holds,fee_move]
  exact ⟨_,p.mem (whole m),p.reg j,p.terminal m j (prices l) e,
    fun u g k => by rw [move_comp]; exact d u _ (compose p.toPlace (whole m) k)⟩

theorem expose (l : Lose o ρ w) (h : H B o ρ w t) :
    ∃ v f, Keep w v (fee t) f ∧ v.A = w.A ∧ Lose o ρ v ∧ duty B v (H B o ρ v) (move f t) := by
  obtain ⟨_,m,_,e,d⟩ := holds.mp h
  obtain ⟨v,f,p,k,_,a,_⟩ := reflect m e le_rfl ∅
  have lv := l.down k.lt.le a
  exact ⟨v,f,p,a,lv,d _ _ k lv⟩

theorem clash (l : Lose o ρ w) (h : H B o ρ w t) (k : H B o ρ w (flip t))
    (p : positive t = true) : False := by
  obtain ⟨_,_,u,_,_,d⟩ := expose l k
  rw [duty.eq_def,pos_move,pos_flip,p] at d
  simp only [Bool.not_true,Bool.false_eq_true,if_false,move_flip,R5KFairCompile.flip_flip] at d
  exact d (h.carry u (by simp [fee,p]))

theorem conflict (l : Lose o ρ w) (h : H B o ρ w t) (k : H B o ρ w (flip t)) : False := by
  cases p : positive t with
  | true => exact clash l h k p
  | false => exact clash l k (by rwa [R5KFairCompile.flip_flip]) (by simp [p])

structure Down (o : OrderD) (ρ : Valuation) (w v : World) (q r : ℕ) (f : X → X) : Prop
    extends Keep w v q f where
  lose : Lose o ρ v
  paid : Pay v r

theorem attempt (l : Lose o ρ w) (pay : Pay w q) (lt : r < q) (low : fee t < r) :
    ∃ v f, Down o ρ w v q r f ∧
      (H B o ρ v (move f t) ∨ ¬duty B v (H B o ρ v) (move f t)) := by
  obtain ⟨v,f,x,a⟩ := fresh pay lt
  by_cases d : ∀ u g, Future v u x g → Lose o ρ u → duty B u (H B o ρ u) (move g (move f t))
  · refine ⟨v,f,⟨a.toKeep,l.down a.lt.le a.same,a.paid⟩,.inl ?_⟩
    rw [holds,fee_move]
    exact ⟨x,a.memx,a.registered _ low.le,lower a.edge low.le,d⟩
  push Not at d
  obtain ⟨u,g,h,lv,bad⟩ := d
  obtain ⟨p,k⟩ := a.follow h
  rw [move_comp] at bad
  exact ⟨u,_,⟨p,lv,k⟩,.inr bad⟩

theorem chooseTag (l : Lose o ρ w) (pay : Pay w q) (lt : r < q) (low : 2*depth t + 2 < r) :
    ∃ v f, Down o ρ w v q r f ∧
      (H B o ρ v (move f t) ∨ H B o ρ v (move f (flip t))) := by
  have chooseNeg {a : Tag} (p : positive a = false) (low' : 2*depth a + 2 < r) :
      ∃ v f, Down o ρ w v q r f ∧
        (H B o ρ v (move f a) ∨ H B o ρ v (move f (flip a))) := by
    obtain ⟨v,f,k,h⟩ := attempt (B := B) (t := a) l pay lt (by simpa [fee,p] using low')
    simp only [duty,pos_move,p,Bool.false_eq_true,if_false,not_not,move_flip] at h ⊢
    exact ⟨v,f,k,h⟩
  cases p : positive t with
  | false => exact chooseNeg p low
  | true =>
    obtain ⟨v,f,k,h⟩ := chooseNeg (a := flip t) (by simp [p]) (by simpa using low)
    rw [R5KFairCompile.flip_flip] at h
    exact ⟨v,f,k,h.symm⟩

theorem fail (l : Lose o ρ w) (pay : Pay w q) (lt : r < q) (low : 2*depth t + 2 < r)
    (neg : H B o ρ w (flip t)) : ∃ v f, Down o ρ w v q r f ∧ ¬duty B v (H B o ρ v) (move f t) := by
  obtain ⟨v,f,k,h|d⟩ := attempt (B := B) (t := t) l pay lt (by unfold fee; split <;> omega)
  · have n := neg.carry k.toKeep (by rw [fee,depth_flip]; split <;> omega)
    rw [move_flip] at n
    exact (conflict k.lose h n).elim
  exact ⟨v,f,k,d⟩

def game (B : Body) (o : OrderD) (L : ℕ) : Arena D World :=
  ⟨World.d,World.A,fun k w => Pay w (bank L k),fun ρ w s a => H B o ρ w (num s a)⟩

variable {w v : World} {k L i : ℕ} {f : X → X} {o : OrderD} {ρ : Valuation} {B : Body}
  {t : Tag} {a b : NumF}

theorem next (len : 5 ≤ L) (p : Down o ρ w v (bank L (k+1)) (bank L k) f) :
    (game B o L).Next (Inc o) ρ w v k :=
  ⟨p.lose,p.paid,p.nums,fun {s a} h d => H.carry (t := num s a) h p.toKeep (cheap (d.trans len) _)⟩

theorem chooseNum (l : Lose o ρ w) (p : Pay w (bank L (k+1))) (d : a.depth ≤ L) :
    ∃ v f, Down o ρ w v (bank L (k+1)) (bank L k) f ∧
      (H B o ρ v (num false a) ∨ H B o ρ v (num true a)) :=
  chooseTag (B := B) (t := num false a) l p (Nat.lt_succ_self (bank L k))
    (by change 2*a.depth + 2 < bank L k; unfold bank; omega)

theorem accept (l : Lose o ρ w) (p : Pay w (bank L (k+1))) (m : i ∈ w.A) :
    ∃ v f, Down o ρ w v (bank L (k+1)) (bank L k) f ∧ H B o ρ v (num true (.num i)) := by
  obtain ⟨v,f,h,e|e⟩ := attempt (B := B) (t := num true (.num i)) l p
    (Nat.lt_succ_self (bank L k)) (cheap (Nat.zero_le _) _)
  · exact ⟨v,f,h,e⟩
  exact (e (h.nums m)).elim

theorem member (l : Lose o ρ w) (h : H B o ρ w (num true (.num i))) : i ∈ w.A := by
  obtain ⟨v,_,_,eq,_,e⟩ := expose l h
  rw [← eq]; exact e

theorem truth {p : Prop} (l : Lose o ρ w) (h : H B o ρ w (num true (.test p))) : p := by
  obtain ⟨_,_,_,_,_,e⟩ := expose l h
  exact e

theorem useImp (l : Lose o ρ w) (p : Pay w (bank L (k+1))) (h : H B o ρ w (num true (.imp a b)))
    (left : H B o ρ w (num true a)) (d : (NumF.imp a b).depth ≤ L) :
    ∃ v f, Down o ρ w v (bank L (k+1)) (bank L k) f ∧ H B o ρ v (num true b) := by
  change max a.depth b.depth + 1 ≤ L at d
  obtain ⟨v,f,k',neg|pos⟩ := chooseNum (B := B) (a := b) l p (by omega)
  · have g : H B o ρ v (num true (.imp a b)) := h.carry k'.toKeep (cheap d _)
    obtain ⟨u,_,r,_,_,s⟩ := expose k'.lose g
    have t : H B o ρ v (num true a) := left.carry k'.toKeep (cheap (show a.depth ≤ L by omega) _)
    change H B o ρ u (num true a) → ¬H B o ρ u (num false b) at s
    exact (s (t.carry r (child (Nat.lt_succ_of_le (le_max_left ..))))
      (neg.carry r (child (Nat.lt_succ_of_le (le_max_right ..))))).elim
  exact ⟨v,f,k',pos⟩

theorem useAll {j : ℕ} {A : ℕ → NumF} (l : Lose o ρ w) (p : Pay w (bank L (k+1)))
    (h : H B o ρ w (num true (.all j A))) (i : ℕ) (d : (A i).depth ≤ j) (e : j ≤ L) :
    ∃ v f, Down o ρ w v (bank L (k+1)) (bank L k) f ∧ H B o ρ v (num true (A i)) := by
  obtain ⟨v,f,h',neg|pos⟩ := chooseNum (B := B) l p (d.trans e)
  · have cap : fee (num true (.all j A)) < bank L (k+1) := by
      change 2*(j+1)+1 < bank L (k+1); unfold bank; omega
    have g : H B o ρ v (num true (.all j A)) := h.carry h'.toKeep cap
    obtain ⟨u,_,r,_,_,s⟩ := expose h'.lose g
    change ∀ y, ¬H B o ρ u (num false (A y)) at s
    exact (s i (neg.carry r (child (Nat.lt_succ_of_le d)))).elim
  exact ⟨v,f,h',pos⟩

theorem rules (B : Body) (o : OrderD) (len : 5 ≤ L) : (game B o L).Rules (Inc o) where
  accept l p i := by
    obtain ⟨v,_,h,a⟩ := accept (B := B) l p i
    exact ⟨v,next len h,a⟩
  decide l p d := by
    obtain ⟨v,_,h,a⟩ := chooseNum (B := B) l p (d.trans len)
    exact ⟨v,next len h,a⟩
  splitAll := by
    intro ρ w k j A l p h d
    obtain ⟨v,f,r,no⟩ := fail (t := num true (.all j A)) (B := B) l p
      (Nat.lt_succ_self (bank L k)) (by change 2*(j+1)+2 < bank L k; unfold bank; omega) h
    change ¬∀ i, ¬H B o ρ v (num false (A i)) at no
    push Not at no
    exact ⟨v,next len r,no⟩
  splitImp := by
    intro ρ w k a b l p h d
    obtain ⟨v,f,r,no⟩ := fail (t := num true (.imp a b)) (B := B) l p
      (Nat.lt_succ_self (bank L k)) (by change 2*(NumF.imp a b).depth+2 < bank L k; unfold bank; omega) h
    change ¬(H B o ρ v (num true a) → ¬H B o ρ v (num false b)) at no
    push Not at no
    exact ⟨v,next len r,no⟩
  useAll l p h i d e := by
    obtain ⟨v,_,r,a⟩ := useAll (B := B) l p h i d (e.trans len)
    exact ⟨v,next len r,a⟩
  useImp l p h x d := by
    obtain ⟨v,_,r,a⟩ := useImp (B := B) l p h x (d.trans len)
    exact ⟨v,next len r,a⟩
  member l h := member (B := B) l h
  truth l h := truth (B := B) l h
  drop := by
    intro ρ w k l p
    obtain ⟨v,f,_,h⟩ := fresh p (Nat.lt_succ_self (bank L k))
    exact ⟨v,next len ⟨h.toKeep,Lose.down l h.lt.le h.same,h.paid⟩,h.lt⟩
  insert := by
    intro ρ w k l p i t
    refine ⟨add w i,⟨?_,p,Finset.subset_insert ..,?_⟩,Finset.mem_insert_self ..⟩
    · intro j m
      rcases Finset.mem_insert.mp m with rfl|m
      · exact t
      exact l j m
    intro s a h d
    exact H.carry (t := num s a) h (addKeep w i (bank L 0)) (cheap (d.trans len) _)
  weaken p h := Pay.lower p (by unfold bank; omega)

theorem start (B : Body) (o : OrderD) (L k : ℕ) (p v : D) (l : p < v)
    (e : graph.edge (J (bank L k)) p.val v.val) (i : ℕ) :
    ∃ w, (game B o L).endAt w = v ∧ (game B o L).nums w = {i} ∧ (game B o L).pay k w := by
  let w : World := ⟨v,{p.val},by simpa using (show p.val < v.val from l),{i},∅⟩
  exact ⟨w,rfl,rfl,p.val,Finset.mem_singleton_self _,edge_iff.mpr e⟩

#print axioms rules
end R5KVarySeed.Game
