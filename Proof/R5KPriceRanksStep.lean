import R5KPriceRanksStack
set_option autoImplicit false
noncomputable section
namespace R5KPriceRanks
open R5KLowerRestart R5KLowerRestart.Inner R5KLowerPrice.Bridge BTBMS
open QB.History (Path Comparable comparable_below)
variable {X : Type} [LinearOrder X] {k n c a b : ℕ} {A : Axis X}
  {f : ℕ → X} {D V U Y Z : Word} {P R Q : Row}

inductive Op (D : Word) : Row → Word → Prop where
  | drop (R : Row) : 2 ≤ D.length → Op D R []
  | cut {P R : Row} {c a b : ℕ} (n : ℕ) (hc : c < D.length)
      (lt : b < a) (shell : ∀ e ∈ P, e.2 ≤ b) :
      Op D (P ++ (c,a)::R) (blocks D c (P ++ [(c,b)]) (n+1))

inductive Step : Word → Word → Prop where
  | act {D : Word} {R : Row} {V : Word} : Op D R V → Step (D ++ [R]) (D ++ V)

theorem Step.next (s : Step U V) (h : History k U) : History k V := by
  cases s with
  | act t => cases t with
    | drop _ l => rw [List.append_nil]; exact .drop h l
    | cut _ l m g => exact .cut h l m g (by omega)

theorem first {n : ℕ} : ∃ t G, blocks D c (P ++ [(c,b)]) (n+1) = (P ++ (c,b)::t)::G := by
  rw [blocks,List.range_succ_eq_map,List.flatMap_cons]
  simp [push,QB.shift]

theorem Step.lt (s : Step U V) (k : ℕ) : Inner.print k V < Inner.print k U := by
  cases s with
  | @act D R V t => cases t with
    | drop _ l => rw [List.append_nil]; exact R5KVarySeed.extend k (by omega) _ _
    | @cut P R c a b n l m =>
      obtain ⟨t,G,e⟩ := first (D:=D) (P:=P) (c:=c) (b:=b) (n:=n)
      rw [e]
      clear e
      induction a,m using Nat.le_induction generalizing R with
      | base => exact R5KVarySeed.cheaper k (by omega) _ _ _ _ _
      | succ a _ ih =>
        exact (ih (R:=[])).trans
          (R5KVarySeed.cheaper k (by omega) _ _ _ _ _)

theorem Step.fall (s : Step U V) (hist : History k U) (h : A.Reads k U f) :
    ∃ g, A.Reads k V g ∧ g (V.length-1) < f (U.length-1) := by
  cases s with
  | @act D R V t => cases t with
    | drop _ l =>
      rw [List.append_nil]
      exact ⟨_,h.left,h.good.2 (by simp; omega) (by simp)⟩
    | @cut P R c a b n hc lt shell =>
      have old := shape hist
      have ctrl := h.last (c,a) (by simp)
      have term : ∀ e ∈ P ++ [(c,b)], e.2 < a ∧ A.Edge k e.2 (f e.1) (f D.length) := by
        intro e he
        rcases List.mem_append.mp he with he|he
        · exact ⟨(shell e he).trans_lt lt,h.last _ (List.mem_append_left _ he)⟩
        obtain rfl := List.mem_singleton.mp he
        exact ⟨lt,A.weaken ctrl lt (h.left.good.1 _ hc)⟩
      have q := change (b:=b) old.last
      obtain ⟨g,r,keep⟩ := Axis.repeatBlock old.left q h.left hc (f D.length)
        (fun _ l => h.good.2 l (by simp)) ctrl term (fun _ => stack old.left hc q) (n+1)
      refine ⟨g,r,?_⟩
      have eq := keep (D.length-1) (by omega)
      rw [QB.shift,if_pos (by omega)] at eq
      rw [List.length_append,block_len hc,List.length_append,List.length_singleton,
        show D.length + (n+1)*(D.length-c)-1 = D.length-1+(n+1)*(D.length-c) by omega,eq]
      exact h.good.2 (by omega) (by simp)

def root (k : ℕ) : Word := [[],[(0,k+5)]]

theorem route (h : History k D) : Path Step (root k) D := by
  induction h with
  | start => exact .nil
  | drop _ l ih => exact ih.trans (.cons (by simpa using (Step.act (.drop _ l))) .nil)
  | @cut D P c a R b n _ l m p s ih =>
    cases n with
    | zero => omega
    | succ n => exact ih.trans (.cons (.act (.cut n l m p)) .nil)

theorem prune (pre : Y <+: Z) (l : 2 ≤ Y.length) : Path Step Z Y := by
  obtain ⟨T,rfl⟩ := pre
  induction T using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact .nil
  | append_singleton T t ih =>
    rw [← List.append_assoc]
    exact .cons (by simpa using (Step.act (D:=Y ++ T) (.drop t (by simp; omega)))) ih

theorem redo {n : ℕ} (hc : c < D.length) (lt : b < a) (shell : ∀ e ∈ P, e.2 ≤ b)
    (pre : P ++ [(c,a)] <+: R) :
    Path Step (D ++ R::V) (D ++ blocks D c (P ++ [(c,b)]) (n+1)) := by
  apply (prune (Y:=D ++ [R]) ⟨V,by simp⟩ (by simp; omega)).trans
  obtain ⟨t,rfl⟩ := pre
  rw [List.append_assoc,List.singleton_append]
  exact .cons (.act (.cut _ hc lt shell)) .nil

theorem earlier {S : Row} {x y : ℕ × ℕ} (h : P ++ x :: R = Q ++ y :: S)
    (lt : P.length < Q.length) : P ++ [x] <+: Q := by
  rcases List.append_eq_append_iff.mp h with ⟨t,rfl,e⟩|⟨t,rfl,_⟩
  · cases t with
    | nil => simp at lt
    | cons z t => rw [List.cons_append,List.cons.injEq] at e; exact ⟨t,by simp [e.1]⟩
  simp at lt

theorem blockPre {m : ℕ} (hc : c < D.length) (l : n ≤ m) :
    Path Step (D ++ blocks D c Q (m+1)) (D ++ blocks D c Q (n+1)) := by
  induction m,l using Nat.le_induction with
  | base => exact .nil
  | succ m _ ih =>
    rw [blocks_next (n:=m+1),← List.append_assoc]
    exact (prune (List.prefix_append ..) (by rw [List.length_append,block_len hc,Nat.succ_mul]; omega)).trans ih

theorem branches (u : Step U Y) (v : Step U Z) : Comparable Step Y Z := by
  cases u with
  | @act D A V p =>
    generalize he : D ++ [A] = E at v
    cases v with
    | @act D' B W' q =>
      obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp he
      cases p with
      | drop _ l => rw [List.append_nil]; exact .inr (prune (List.prefix_append ..) l)
      | @cut P R c a i n hc lt shell =>
        generalize he : P ++ (c,a) :: R = E at q
        cases q with
        | drop _ l => rw [List.append_nil]; exact .inl (prune (List.prefix_append ..) l)
        | @cut Q S d a' j m hd lt' shell' =>
          rcases lt_trichotomy P.length Q.length with h|h|h
          · obtain ⟨t,G,e⟩ := first (D:=D) (P:=Q) (c:=d) (b:=j) (n:=m)
            rw [e]
            exact .inr (redo hc lt shell ((earlier he h).trans (List.prefix_append ..)))
          · obtain ⟨rfl,he'⟩ := List.append_inj he h
            obtain ⟨eq,_⟩ := List.cons.inj he'
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
            rcases lt_trichotomy i j with l|rfl|l
            · obtain ⟨t,G,e⟩ := first (D:=D) (P:=P) (c:=c) (b:=j) (n:=m)
              rw [e]
              exact .inr (redo hc l shell ⟨t,by simp⟩)
            · exact (Nat.le_total m n).imp (blockPre hc) (blockPre hc)
            · obtain ⟨t,G,e⟩ := first (D:=D) (P:=P) (c:=c) (b:=i) (n:=n)
              rw [e]
              exact .inl (redo hc l shell' ⟨t,by simp⟩)
          · obtain ⟨t,G,e⟩ := first (D:=D) (P:=P) (c:=c) (b:=i) (n:=n)
            rw [e]
            exact .inl (redo hd lt' shell' ((earlier he.symm h).trans (List.prefix_append ..)))

theorem paths [WellFoundedLT X] (h : History k U) (r : A.Reads k U f)
    (p : Path Step U Y) (q : Path Step U Z) : Comparable Step Y Z := by
  generalize eq : f (U.length-1) = x
  induction x using (wellFounded_lt (α:=X)).induction generalizing U Y Z f with
  | h x ih =>
    apply comparable_below branches _ p q
    intro T s Y Z a b
    obtain ⟨g,m,l⟩ := s.fall h r
    exact ih _ (l.trans_eq eq) (s.next h) m a b rfl

theorem travel (p : Path Step U Y) (h : History k U) (r : A.Reads k U f) :
    History k Y ∧ ∃ g, A.Reads k Y g ∧ g (Y.length-1) ≤ f (U.length-1) := by
  induction p generalizing f with
  | nil => exact ⟨h,_,r,le_rfl⟩
  | cons e _ ih =>
    obtain ⟨g,m,l⟩ := e.fall h r
    obtain ⟨u,t,v,b⟩ := ih (e.next h) m
    exact ⟨u,t,v,(b.trans_lt l).le⟩

theorem descent [WellFoundedLT X] (h : History k U) (w : History k V) (r : A.Reads k U f)
    (l : Inner.print k V < Inner.print k U) : ∃ g, A.Reads k V g ∧ g (V.length-1) < f (U.length-1) := by
  obtain ⟨_,i⟩ := Axis.Reads.start A k
  rcases paths (U:=root k) .start i (route h) (route w) with p|p
  · obtain e|⟨Y,a,b⟩ := p.last
    · subst V; exact (lt_irrefl _ l).elim
    obtain ⟨t,g,m,v⟩ := travel a h r
    obtain ⟨_,y,z⟩ := b.fall t m
    exact ⟨_,y,z.trans_le v⟩
  suffices le : Inner.print k U ≤ Inner.print k V from (l.not_ge le).elim
  clear * - p k
  induction p with
  | nil => exact le_rfl
  | cons e _ ih => exact ih.trans (e.lt k).le
end R5KPriceRanks
