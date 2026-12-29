import OrdinalBridge.Intervals
import IBLPShift.Ranks
import IBLPShift.Epsilon

/-! Strict standard initial segments and the seven-row table for 03011–0302. -/
set_option autoImplicit false
namespace OrdinalBridge
open IBLP IBLP.WF030 IBLP.Shift OneY.PairPTO

variable {X Y : Diagram} {α : Ordinal.{0}}

private theorem top_path : Path D (op D 2) := .single _ _ (sound030.always _)

/-- On the actual 030 tree, the order of keys is exactly the order of ranks. -/
theorem rank_lt_iff (p : Path D X) (q : Path D Y) : R X < R Y ↔ keys X < keys Y := by
  constructor
  · intro lt
    rcases sound030.tri p q with d|rfl|d
    · exact (sound030.order p q).mp d
    · exact (lt_irrefl _ lt).elim
    exact (lt_asymm lt (des_lt (sound030.ofPath p) d)).elim
  exact fun h => des_lt (sound030.ofPath q) ((sound030.order p q).mpr h)

private theorem path_rank_le (s : Sound X) (p : Path X Y) : R Y ≤ R X := by
  rcases pathCases p with rfl|d
  · exact le_rfl
  exact (des_lt s d).le

/-- A positive rank below the upper cut already forces a standard diagram
    into the 030 tree. This also rules out the default value of `R`. -/
theorem inside_of_rank (s : Standard X) (lo : R U < R X) (hi : R X < R (op D 2)) :
    Inside X := by
  have sx : Sound X := by
    by_contra h
    rw [show R X = 0 from dif_neg h] at lo
    exact lo.not_ge bot_le
  have no : ¬ Path X D := fun p =>
    hi.not_ge ((path_rank_le sound030 top_path).trans (path_rank_le sx p))
  have c : Contains X := by
    obtain ⟨i,is,rfl⟩ := s
    exact opCompatible.close (entry_mem (i+2)) is
  have p : Path D X := by
    rcases c with a|a|a
    · have t := (Path.ofPrefix a).next 3 ((sx.prefix a).always 3)
      apply (no _).elim
      rw [← I030]
      exact t.next 0 ((sx.ofPath t).always 0)
    · exact (no (Path.ofPrefix a)).elim
    exact a
  exact ⟨s, (rank_lt_iff (reachable 37 (by decide)) p).mp lo, (rank_lt_iff p top_path).mp hi⟩

/-- Uniqueness is among all standard diagrams, with no range condition on the diagram. -/
theorem unique_standard_rank (lo : R U < α) (hi : α < R (op D 2)) :
    ∃! X, Standard X ∧ R X = α := by
  obtain ⟨X,p,_,e⟩ := strict_path top_path hi
  refine ⟨X, ⟨(fromD p).1,e⟩, ?_⟩
  rintro Y ⟨s,f⟩
  have q := (inside_of_rank s (f.symm ▸ lo) (f.symm ▸ hi)).path
  rcases sound030.tri q p with d|h|d
  · exact ((des_lt (sound030.ofPath p) d).ne (f.trans e.symm)).elim
  · exact h
  exact ((des_lt (sound030.ofPath q) d).ne (e.trans f.symm)).elim

/-- The type of the strict initial segment of *all* standard diagrams. -/
def StrictType (X : Diagram) (α : Ordinal.{0}) : Prop :=
  ∃ w : IsWellOrder (Beneath X) (priorTo X), @Ordinal.type _ (priorTo X) w = α

/-- The type characterization also identifies the same unique standard diagram
    when the well-order certificate is supplied independently of `order_below`. -/
theorem strictType_iff_rank (s : Standard X) (lo : R U < α) (hi : α < R (op D 2)) :
    StrictType X α ↔ R X = α := by
  constructor
  · rintro ⟨w,e⟩
    have lt : keys X < keys (op D 2) := by
      by_contra ge
      letI := order_below top_path
      let emb : RelEmbedding (priorTo (op D 2)) (priorTo X) :=
        ⟨⟨fun y => ⟨y.val,y.property.1,lt_of_lt_of_le y.property.2 (le_of_not_gt ge)⟩,
          fun _ _ eq => Subtype.ext (congrArg (fun z : Beneath X => z.val) eq)⟩,Iff.rfl⟩
      exact hi.not_ge ((strict_rank top_path).symm.le.trans (emb.ordinal_type_le.trans e.le))
    have p := below_path top_path ⟨X,s,lt⟩
    exact (strict_rank p).symm.trans e
  intro e
  have p := (inside_of_rank s (e.symm ▸ lo) (e.symm ▸ hi)).path
  exact ⟨order_below p,(strict_rank p).trans e⟩

theorem unique_strict_type (lo : R U < α) (hi : α < R (op D 2)) :
    ∃! X, Standard X ∧ StrictType X α := by
  apply (existsUnique_congr _).mpr (unique_standard_rank lo hi)
  exact fun X => and_congr_right fun s => strictType_iff_rank s lo hi

/-- The half-open ordinal intervals of the table are exactly the seven-row classes. -/
theorem rank_index_iff (h : Inside X) (i : Nat) (a : 1 ≤ i) (b : i ≤ 36) :
    X.take 7 = cut i ↔ R (cut i) ≤ R X ∧ R X < R (cut (i-1)) := by
  have l := rank_lt_iff h.path (reachable i (by omega))
  have r := rank_lt_iff h.path (reachable (i-1) (by omega))
  have c := (exact_cells h).2.1 i
  constructor
  · intro e
    obtain ⟨_,_,u,v⟩ := c.mpr ⟨a,b,e⟩
    exact ⟨le_of_not_gt (fun t => u (l.mp t)), r.mpr v⟩
  rintro ⟨u,v⟩
  exact (c.mp ⟨a,b,fun t => u.not_gt (l.mpr t),r.mp v⟩).2.2

/-- The actual strict type, rank and unique row index of every ordinal in the window. -/
theorem rank_cells (lo : R U < α) (hi : α < R (op D 2)) :
    ∃! X, Standard X ∧ R X = α ∧ StrictType X α ∧
      ∃! i : Nat, 1 ≤ i ∧ i ≤ 36 ∧ X.take 7 = cut i := by
  obtain ⟨X,⟨s,e⟩,uniq⟩ := unique_standard_rank lo hi
  have h := inside_of_rank s (e.symm ▸ lo) (e.symm ▸ hi)
  obtain ⟨⟨i,t⟩,iff,unique⟩ := exact_cells h
  exact ⟨X,⟨s,e,(strictType_iff_rank s lo hi).mpr e,
    i,(iff i).mp t,fun j u => unique j i ((iff j).mpr u) t⟩,
    fun Y u => uniq Y ⟨u.1,u.2.1⟩⟩

theorem unique_rank_index (lo : R U < α) (hi : α < R (op D 2)) :
    ∃! i : Nat, 1 ≤ i ∧ i ≤ 36 ∧ R (cut i) ≤ α ∧ α < R (cut (i-1)) := by
  obtain ⟨X,⟨s,e,_,index⟩,_⟩ := rank_cells lo hi
  have h := inside_of_rank s (e.symm ▸ lo) (e.symm ▸ hi)
  rw [← e]
  apply (existsUnique_congr _).mp index
  exact fun i => and_congr_right fun a => and_congr_right fun b => rank_index_iff h i a b

/-- With repeated ranks the middle singleton (index 19) can also be eventual. -/
theorem rank_stabilize_mono (a : Nat → Ordinal.{0}) (lo : ∀ n, R U < a n)
    (hi : ∀ n, a n < R (op D 2)) (inc : Monotone a) :
    ∃ i N : Nat, 1 ≤ i ∧ i ≤ 36 ∧
      ∀ m, N ≤ m → ∀ X, Standard X → R X = a m → X.take 7 = cut i := by
  classical
  have occurs : ∃ i, ∃ n X, Standard X ∧ R X = a n ∧ InCell X i := by
    obtain ⟨Y,⟨s,e⟩,_⟩ := unique_standard_rank (lo 0) (hi 0)
    obtain ⟨i,c⟩ := select (inside_of_rank s (e.symm ▸ lo 0) (e.symm ▸ hi 0))
    exact ⟨i,0,Y,s,e,c⟩
  obtain ⟨N,Y,sy,ey,c⟩ := Nat.find_spec occurs
  have q := inside_of_rank sy (ey.symm ▸ lo N) (ey.symm ▸ hi N)
  refine ⟨Nat.find occurs,N,c.1,c.2.1,?_⟩
  intro m b X s e
  have p := inside_of_rank s (e.symm ▸ lo m) (e.symm ▸ hi m)
  obtain ⟨j,t⟩ := select p
  have ge : Nat.find occurs ≤ j := Nat.find_min' occurs ⟨m,X,s,e,t⟩
  have le : R Y ≤ R X := by rw [ey,e]; exact inc b
  have eq := Nat.le_antisymm (index_contra c t (fun lt =>
    le.not_gt ((rank_lt_iff p.path q.path).mpr lt))) ge
  rw [← eq]
  exact prefix7 p.path t

/-- For every strictly increasing sequence in the window there is one eventual
    seven-row prefix, independently of the choice of representatives. -/
theorem rank_stabilize (a : Nat → Ordinal.{0}) (lo : ∀ n, R U < a n)
    (hi : ∀ n, a n < R (op D 2)) (inc : StrictMono a) :
    ∃ i N : Nat, 1 ≤ i ∧ i ≤ 36 ∧ i ≠ 19 ∧
      ∀ m, N ≤ m → ∀ X, Standard X → R X = a m → X.take 7 = cut i := by
  choose x hx using fun n => (unique_standard_rank (lo n) (hi n)).exists
  have h (n : Nat) : Inside (x n) :=
    inside_of_rank (hx n).1 ((hx n).2.symm ▸ lo n) ((hx n).2.symm ▸ hi n)
  have lt (m n : Nat) (b : m < n) : keys (x m) < keys (x n) := by
    apply (rank_lt_iff (h m).path (h n).path).mp
    rw [(hx m).2,(hx n).2]
    exact inc b
  obtain ⟨i,N,l,u,ne,t⟩ := stabilize x h lt
  refine ⟨i,N,l,u,ne,?_⟩
  intro m b X s e
  rw [(unique_standard_rank (lo m) (hi m)).unique ⟨s,e⟩ (hx m)]
  exact t m b

theorem cut34_eq : R (cut 34) = epsilonAbove (R U) :=
  after_eq (X := U) (by decide) (reachable 34 (by decide))

#print axioms unique_standard_rank
#print axioms strictType_iff_rank
#print axioms unique_strict_type
#print axioms rank_index_iff
#print axioms rank_cells
#print axioms unique_rank_index
#print axioms rank_stabilize_mono
#print axioms rank_stabilize
#print axioms cut34_eq
end OrdinalBridge
