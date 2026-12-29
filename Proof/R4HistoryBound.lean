import R4HistoryProjection

/-! Each cropped edge lifts to a real step of output length at most twice
the window size, followed by erasures. This bound is on actual intermediate
words, not merely on the projected states. -/
set_option autoImplicit false
namespace QB.History
variable {X : Type} {lt : X → X → Prop} {A B : X → Prop}
  {P U V W : Word X} {r d : Row X} {i j c n : Nat} {x : X}
variable {L : Nat}

theorem blocks_length (f : Nat → Row X → Row X) (r : Row X) (v : Word X) (i n : Nat) :
    (blocks f r v i n).length = n * (v.length+1) := by
  induction n generalizing i with
  | zero => simp [blocks]
  | succ n ih => simp [blocks,ih,Nat.succ_mul,Nat.add_comm,Nat.add_assoc]

theorem cut_cap (h : P.length + 1 ≤ L) (c n : Nat) (r : Row X) :
    ∃ m, (P ++ cut P c r m).length ≤ 2*L ∧
      (P ++ cut P c r m).take L = (P ++ cut P c r n).take L := by
  induction n with
  | zero =>
    refine ⟨0, ?_,rfl⟩
    simp [cut, blocks_length]
    omega
  | succ n ih =>
    by_cases g : (P ++ cut P c r n).length < L
    · refine ⟨n+1, ?_,rfl⟩
      have e : (P ++ cut P c r (n+1)).length =
          (P ++ cut P c r n).length + ((P.drop c).length+1) := by
        simp only [List.length_append,cut,blocks_length]
        rw [Nat.succ_mul (n+1), Nat.add_assoc]
      rw [e,List.length_drop]; omega
    · have hp : cut P c r n <+: cut P c r (n+1) := blocks_prefix _ _ _ (Nat.le_succ _) _
      obtain ⟨t,ht⟩ := hp
      obtain ⟨m,hm,eq⟩ := ih
      exact ⟨m,hm,by rw [eq,← ht,← List.append_assoc,List.take_append_of_le_length
        (show L ≤ (P ++ cut P c r n).length by omega)]⟩

theorem Edge.cap (e : Edge lt A L U V) : ∃ W,
    Step lt A U W ∧ U.length ≤ L ∧ W.length ≤ 2*L ∧ W.take L = V := by
  cases e with
  | crop h a =>
    cases a with
    | @act P r t act =>
      have hp : P.length+1 ≤ L := by simpa using h
      cases act with
      | erase => exact ⟨_,.act (.erase _),h,by simp; omega,rfl⟩
      | write p hx hw => exact ⟨_,.act (.write p hx hw),h,by simp; omega,rfl⟩
      | @first c d q n hd =>
        obtain ⟨m,hm,eq⟩ := cut_cap hp c n d
        exact ⟨_,.act (.first q m hd),h,hm,eq⟩
      | @second c d p n hd =>
        obtain ⟨m,hm,eq⟩ := cut_cap hp c n ⟨some p,d.second⟩
        exact ⟨_,.act (.second p m hd),h,hm,eq⟩

def Limited (lt : X → X → Prop) (A : X → Prop) (N : Nat) (U V : Word X) : Prop :=
  Step lt A U V ∧ U.length ≤ N ∧ V.length ≤ N

variable {N : Nat}

theorem limited_erase (h : V <+: U) (hu : U.length ≤ N) : Path (Limited lt A N) U V := by
  obtain ⟨t,rfl⟩ := h
  induction t generalizing V with
  | nil => rw [List.append_nil]; exact .nil
  | cons r t ih =>
    rw [show V ++ r :: t = (V ++ [r]) ++ t by simp] at *
    refine (ih hu).trans (.cons ⟨?_,?_,?_⟩ .nil)
    · simpa using (Step.act (Action.erase (lt:=lt) (A:=A) (P:=V) r))
    · simp at *; omega
    · simp at *; omega

theorem limited_lift (g : 2*L ≤ N) (p : Path (Edge lt A L) U V) :
    Path (Limited lt A N) U V := by
  induction p with
  | nil => exact .nil
  | cons e _ ih =>
    obtain ⟨W,a,h1,h2,rfl⟩ := e.cap
    exact .cons ⟨a,by omega,by omega⟩ ((limited_erase (List.take_prefix _ _) (by omega)).trans ih)

theorem limited_run (p : Path (Limited lt A N) U V) : Run lt A U V := by
  induction p with
  | nil => exact .nil
  | cons e _ ih => exact .cons e.1 ih

/-- Every actual path has a replacement bounded solely by its endpoints. -/
theorem limited_iff (ord : Linear lt) :
    Path (Limited lt (Visible V) (max U.length (2*V.length))) U V ↔
    Run lt (fun _ => True) U V := by
  refine ⟨fun p => run_mono (limited_run p) (fun _ _ => trivial),fun p => ?_⟩
  have q := normalize ord p (B:=Visible V) (fun _ => id)
  exact (limited_erase (List.take_prefix V.length U) (Nat.le_max_left _ _)).trans
    (limited_lift (Nat.le_max_right _ _) ((projection_iff (Nat.le_refl _)).mpr q))

theorem lower_limited (ord : Linear lt) (p : Generated lt n U) (q : Generated lt n V)
    (h : Below lt V U) :
    let E := Limited lt (Visible V) (max U.length (2*V.length))
    ∃ T, Path E U T ∧ E T V := by
  obtain ⟨T,g,a⟩ := (lower_generated ord p q).mp h
  have l := (limited_iff ord).mpr (run_mono (g.trans a.run) (fun _ _ => trivial))
  rcases l.last with rfl|e
  · exact False.elim (ord.irrefl _ h)
  · exact e

#print axioms limited_iff
#print axioms lower_limited
end QB.History
