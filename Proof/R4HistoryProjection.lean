import R4HistoryOrder

/-! Comparison of immediate branches. Truncation and lifting, including the
case where a real edge becomes stationary. -/
set_option autoImplicit false
namespace QB.History
variable {X : Type} {lt : X → X → Prop} {A B : X → Prop}
  {P U V W : Word X} {r d : Row X} {i j c n : Nat} {x : X}

abbrev Comparable {α : Type} (E : α → α → Prop) (u v : α) :=
  Path E u v ∨ Path E v u

theorem blocks_prefix (f : Nat → Row X → Row X) (r : Row X) (v : Word X)
    {m n : Nat} (h : m ≤ n) (i : Nat) : blocks f r v i m <+: blocks f r v i n := by
  induction m generalizing i n with
  | zero => simp [blocks]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨t,ht⟩ := ih (Nat.le_of_succ_le_succ h) (i+1)
      exact ⟨t,by simp only [blocks,List.cons_append,List.append_assoc,ht]⟩

theorem cut_shorter (P : Word X) (c : Nat) (r : Row X) {m n : Nat} (h : m ≤ n) :
    Run lt A (P ++ cut P c r n) (P ++ cut P c r m) := by
  have hp : cut P c r m <+: cut P c r n := blocks_prefix _ _ _ (Nat.succ_le_succ h) _
  obtain ⟨t,ht⟩ := hp
  exact erasePrefix ⟨t,by rw [List.append_assoc,ht]⟩

theorem compare_cuts (P : Word X) (c : Nat) (r : Row X) (m n : Nat) :
    Comparable (Step lt A) (P ++ cut P c r n) (P ++ cut P c r m) :=
  (Nat.le_total m n).imp (cut_shorter _ _ _) (cut_shorter _ _ _)

theorem first_again {q : Second X} (hd : (root :: P)[c]? = some d) (n : Nat)
    (a : Action lt A P ⟨some c,q⟩ V) :
    Comparable (Step lt A) (P ++ cut P c d n) (P ++ V) := by
  cases a with
  | erase => rw [List.append_nil]; exact .inl (eraseSuffix _ _)
  | first _ _ he =>
    obtain rfl := Option.some.inj (hd.symm.trans he)
    exact compare_cuts _ _ _ _ _
  | @second k donor _ m _ =>
    obtain ⟨t,e⟩ := cut_starts P k ⟨some c,donor.second⟩ m
    rw [e]
    exact .inr ((erasePrefix ⟨t,by simp⟩).trans (Step.act (.first donor.second n hd)).run)
  | @write x _ _ _ _ =>
    exact .inr ((erasePrefix ⟨[atom c x],by simp [atom]⟩).trans
      (Step.act (.first (.label x) n hd)).run)

theorem write_again {x y : X} (P : Word X) (p : Nat) (hx : A x) (h : lt x y) :
    Run lt A (P ++ [atom p y,atom p y]) (P ++ [atom p x,atom p x]) :=
  (erasePrefix ⟨[atom p y],by simp [atom]⟩).trans
    (Step.act (.write (q:=.label y) p hx h)).run

theorem branches (ord : Linear lt) (a : Action lt A P r U) (b : Action lt A P r V) :
    Comparable (Step lt A) (P ++ U) (P ++ V) := by
  cases a with
  | erase => rw [List.append_nil]; exact .inr (eraseSuffix _ _)
  | first _ n hd => exact first_again hd n b
  | second p n hd =>
    cases b with
    | erase => rw [List.append_nil]; exact .inl (eraseSuffix _ _)
    | first _ m he => exact (first_again he m (.second p n hd)).symm
    | second _ _ he =>
      obtain rfl := Option.some.inj (hd.symm.trans he)
      exact compare_cuts _ _ _ _ _
    | write _ _ h => contradiction
  | @write x q p hx h =>
    cases b with
    | erase => rw [List.append_nil]; exact .inl (eraseSuffix _ _)
    | first _ m he => exact (first_again he m (.write p hx h)).symm
    | second => contradiction
    | @write y _ _ hy _ =>
      rcases ord.tri x y with g|rfl|g
      · exact .inr (write_again _ _ hx g)
      · exact .inl .nil
      · exact .inl (write_again _ _ hy g)

theorem Step.branches (ord : Linear lt) (a : Step lt A W U) (b : Step lt A W V) :
    Comparable (Step lt A) U V := by
  cases a with
  | @act P r t ha =>
    generalize e : P ++ [r] = D at b
    cases b with
    | act hb =>
      obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp e
      exact History.branches ord ha hb

/-- Real step from a short word followed by cropping. -/
inductive Edge (lt : X → X → Prop) (A : X → Prop) (L : Nat) : Word X → Word X → Prop where
  | crop {u v : Word X} (h : u.length ≤ L) (e : Step lt A u v) : Edge lt A L u (v.take L)

variable {L : Nat}

theorem Step.project (e : Step lt A U V) (L : Nat) :
    Path (Edge lt A L) (U.take L) (V.take L) := by
  by_cases h : U.length ≤ L
  · rw [List.take_of_length_le h]
    exact .cons (.crop h e) .nil
  cases e with
  | @act P r t a =>
    have hp : L ≤ P.length := by simp at h; omega
    rw [List.take_append_of_le_length hp, List.take_append_of_le_length hp]
    exact .nil

theorem project (p : Run lt A U V) (L : Nat) :
    Path (Edge lt A L) (U.take L) (V.take L) := by
  induction p with
  | nil => exact .nil
  | cons e _ ih => exact (e.project L).trans ih

theorem Edge.lift (e : Edge lt A L U V) : Run lt A U V := by
  cases e with
  | crop _ e => exact .cons e (erasePrefix (List.take_prefix _ _))

theorem lift (p : Path (Edge lt A L) U V) : Run lt A U V := by
  induction p with
  | nil => exact .nil
  | cons e _ ih => exact e.lift.trans ih

theorem projection_iff (h : V.length ≤ L) :
    Path (Edge lt A L) (U.take L) V ↔ Run lt A U V := by
  refine ⟨fun p => (erasePrefix (List.take_prefix _ _)).trans (lift p), fun p => ?_⟩
  simpa only [List.take_of_length_le h] using project p L

theorem Edge.branches (ord : Linear lt) (a : Edge lt A L W U) (b : Edge lt A L W V) :
    Comparable (Edge lt A L) U V := by
  cases a with
  | crop _ a =>
    cases b with
    | crop _ b => exact (Step.branches ord a b).imp (project · L) (project · L)

theorem Edge.length (e : Edge lt A L U V) : V.length ≤ L := by
  cases e; simp [Nat.min_le_left]

theorem Edge.below (ord : Linear lt) (hu : Valid U) (e : Edge lt A L U V) : Below lt V U := by
  cases e with
  | @crop v _ a =>
    have h : Run lt A v (v.take L) := erasePrefix (List.take_prefix _ _)
    rcases run_down ord h (a.valid hu) with eq | g
    · rw [← eq]; exact a.below hu
    · exact List.lex_trans ord.row_trans g (a.below hu)

/-- A graph where immediate successors are comparable has comparable
reachable endpoints, provided we have induction along the edges. -/
theorem comparable_below {α : Type} {E : α → α → Prop} {w : α}
    (branch : ∀ {u v}, E w u → E w v → Comparable E u v)
    (ih : ∀ {z}, E w z → ∀ {u v}, Path E z u → Path E z v → Comparable E u v)
    {u v : α} (p : Path E w u) (q : Path E w v) : Comparable E u v := by
  cases p with
  | nil => exact .inl q
  | cons a p =>
    cases q with
    | nil => exact .inr (.cons a p)
    | cons b q =>
      rcases branch a b with h|h
      · exact ih a p (h.trans q)
      · exact ih b (h.trans p) q

def Supported (A : X → Prop) (U : Word X) := ∀ x, Visible U x → A x

theorem run_supported (p : Run lt A U V) (h : Supported A U) : Supported A V :=
  fun x hx => (run_visible p hx).elim (h x) id

theorem graph_comparable (ord : Linear lt) (K : List X)
    (hw : W.length ≤ L) (hv : Valid W) (hs : Supported (· ∈ K) W)
    (p : Path (Edge lt (· ∈ K) L) W U) (q : Path (Edge lt (· ∈ K) L) W V) :
    Comparable (Edge lt (· ∈ K) L) U V := by
  let E := Edge lt (· ∈ K) L
  let C := fun T => Valid T → Supported (· ∈ K) T →
    ∀ {u v}, Path E T u → Path E T v → Comparable E u v
  suffices h : C W from h hv hs p q
  refine boundedLexInduction (code lt K) L C ?_ W hw
  intro T _ ih v s u w
  apply comparable_below (Edge.branches ord)
  intro z e
  have e' : Edge lt (· ∈ K) L T z := e
  have sz := run_supported e'.lift s
  intro l r
  exact ih z e'.length (lex_code ord (e'.below ord v) sz) (run_valid e'.lift v) sz

theorem comparable (ord : Linear lt) (hw : Valid W) (p : Run lt A W U) (q : Run lt B W V) :
    Comparable (Step lt (fun _ => True)) U V := by
  let K := inventory W ++ inventory U ++ inventory V
  let L := max U.length V.length
  have hU : U.length ≤ L := Nat.le_max_left _ _
  have hV : V.length ≤ L := Nat.le_max_right _ _
  have hu : Supported (· ∈ K) U := by
    intro x hx; simp [K, mem_inventory, hx]
  have hv : Supported (· ∈ K) V := by
    intro x hx; simp [K, mem_inventory, hx]
  have pi := (projection_iff hU).mpr (normalize ord p hu)
  have qi := (projection_iff hV).mpr (normalize ord q hv)
  have ht : Run lt (· ∈ K) W (W.take L) := erasePrefix (List.take_prefix _ _)
  have hs : Supported (· ∈ K) W := by
    intro x hx; simp [K, mem_inventory, hx]
  have graph := graph_comparable ord K (by simp [Nat.min_le_left]) (run_valid ht hw) (run_supported ht hs) pi qi
  exact graph.imp (fun g => run_mono (lift g) (fun _ _ => trivial))
    (fun g => run_mono (lift g) (fun _ _ => trivial))

/-- The last real action is exposed for the physical spare-head construction.
All newly written labels, including any in the last action, occur in V. -/
theorem lower (ord : Linear lt) (hw : Valid W) (p : Run lt A W U) (q : Run lt B W V)
    (h : Below lt V U) : Descent lt (Visible V) U V := by
  have hv := run_valid q hw
  rcases comparable ord hw p q with g|g
  · rcases (normalize ord g (B:=Visible V) (fun _ => id)).last with rfl|hp
    · exact False.elim (ord.irrefl _ h)
    · exact hp
  · rcases run_down ord g hv with rfl|hg
    · exact False.elim (ord.irrefl _ h)
    · exact False.elim (ord.irrefl _ (List.lex_trans ord.row_trans hg h))

theorem lower_generated (ord : Linear lt) (p : Generated lt n U) (q : Generated lt n V) :
    Below lt V U ↔ Descent lt (Visible V) U V := by
  refine ⟨lower ord (valid_Z n) p q, ?_⟩
  rintro ⟨T,g,e⟩
  have hu := run_valid p (valid_Z n)
  have h := e.below (run_valid g hu)
  rcases run_down ord g hu with rfl|h'
  · exact h
  · exact List.lex_trans ord.row_trans h h'

#print axioms projection_iff
#print axioms graph_comparable
#print axioms lower_generated
end QB.History
