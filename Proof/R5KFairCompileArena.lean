import R5KFairCompileHolds

/-! All numerical moves are paid by a single edge. No assumption about
how the source membership test will be interpreted is needed here. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairCompile
open R5KLowerGap R5KLowerRestart.FairRun R5KWorlds Tag

def bank (L k : ℕ) := 2*L + 3 + k

def game (B : Body) (o : OrderD) (L : ℕ) : Arena D World :=
  ⟨World.d,World.A,fun k w => Pay w (bank L k),fun ρ w s a => H B o ρ w (num s a)⟩

variable {w v : World} {k L i : ℕ} {f : X → X} {o : OrderD} {ρ : Valuation} {B : Body}
  {t : Tag} {a b : NumF}

theorem cheap (d : depth t ≤ L) (k : ℕ) : fee t < bank L k := by
  unfold fee bank; split <;> omega

theorem child {u : Tag} (l : depth t < depth u) : fee t < fee u := by
  unfold fee; split <;> split <;> omega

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
  let w : World := ⟨v,{p.val},by simpa using (show p.val < v.val from l),{i},0⟩
  exact ⟨w,rfl,rfl,p.val,Finset.mem_singleton_self _,e⟩

def publicGame (B : Body) (o : OrderD) (len : 5 ≤ L) : graph.Public World o :=
  ⟨game B o L,rules B o len,fun k => ⟨_,start B o L k⟩⟩

#print axioms publicGame
end R5KFairCompile
