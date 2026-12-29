import R5KLowerPriceOrder

/-! A surplus column at any depth gives a real spare bare head. -/
set_option autoImplicit false
namespace R5KLowerPrice
open BTBMS QB.History.Phys
open R4Validity (enc enc_snoc col_snoc enc_empty)
variable {D V O X Y : W} {A T P S : Column} {p y c n : Nat}

theorem chain {e v w : Forest} (a : Reach e v) (b : Reach v w) : Reach e w := by
  obtain ⟨l,h⟩ := a
  obtain ⟨k,g⟩ := b
  exact ⟨l ++ k,by rw [follow_append,h]; exact g⟩

theorem prune_cols (std : IsStd (frame O S y (D ++ V))) :
    Reach (frame O S y (D ++ V)) (frame O S y D) := by
  apply reach_atom std
  rw [enc_frame,enc_frame]
  apply R4Prefix.AtomPrefix.inside
  apply R4Prefix.AtomPrefix.columns
  simp only [R4Validity.columns,Tree.cols]
  exact (List.prefix_append ..).map _

theorem prune_row (std : IsStd (frame O S y (D ++ [P ++ A]))) (ne : P ≠ []) :
    Reach (frame O S y (D ++ [P ++ A])) (frame O S y (D ++ [P])) := by
  apply reach_atom std
  rw [enc_frame,enc_frame,enc_snoc,enc_snoc]
  apply R4Prefix.AtomPrefix.inside
  apply R4Prefix.AtomPrefix.heads
  · exact mt (R4Validity.col_nil _).mp ne
  rw [R4Validity.entries,R4Validity.entries]
  exact (List.prefix_append ..).map _

def bareAt (O : W) (S : Column) (y : Nat) (D : W) (p : Nat) :=
  frame O S y (D ++ [[(p,.empty)]])

def out (O : W) (S : Column) (y : Nat) (D : W) : Forest :=
  .node (O ++ [S ++ [(y,.node D),(y,.empty)]])

theorem bare_clip (std : IsStd (frame O S y (D ++ A :: V))) (lead : Leads p A) :
    Reach (frame O S y (D ++ A :: V)) (bareAt O S y D p) := by
  obtain ⟨H,G,rfl⟩ := lead
  apply reach_atom std
  rw [bareAt,enc_frame,enc_frame]
  apply R4Prefix.AtomPrefix.inside
  apply R4Prefix.fragment
  rw [enc_snoc,show [(p,Tree.empty)] = [] ++ [(p,.empty)] by rfl,col_snoc,enc_empty]
  refine .slot (c:=R4Validity.col ((p,H)::G)) (cs:=V.map R4Validity.col)
    (es:=G.map R4Validity.cell) (h:=enc H) ?_ ?_ (.empty _)
  · simp [R4Validity.columns,Tree.cols]
  rw [R4Validity.entries,R4Validity.entries]; rfl

theorem back (h : Heads O.length D) (hc : c < D.length)
    (std : IsStd (bareAt O S y D (O.length+1+c))) :
    Reach (bareAt O S y D (O.length+1+c)) (bareAt O S y D O.length) := by
  have one (j : Nat) (hj : j < D.length) (st : IsStd (bareAt O S y D (O.length+1+j))) :
      Reach (bareAt O S y D (O.length+1+j)) (bareAt O S y D (O.length+j)) := by
    have p := NonemptyReach.single (expand_frame (O:=O) (S:=S) (y:=y) (T:=[]) hj 1)
    refine chain p.reach (bare_clip (p.reach.std st) ?_)
    obtain ⟨H,G,e⟩ := h j _ (List.getElem?_eq_getElem hj)
    have eq : D.getD j [] = (O.length+j,H)::G := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,e]; rfl
    simp only [rest,eq]; simp [rootAppendingStart,QB.History.Phys.control,scanCount,Tree.mapCol,Leads]
  induction c with
  | zero => exact one _ hc std
  | succ c ih =>
    have p := one _ hc std
    rw [show O.length+(c+1) = O.length+1+c by omega] at p
    exact chain p (ih (by omega) (p.std std))

theorem last_split (std : IsStd (bareAt O S y D O.length)) :
    NonemptyReach (bareAt O S y D O.length) (out O S y D) := by
  let B := enc (.node O)
  let H := enc (.node D)
  let A := R4Validity.col S
  let i := if A = .nil then 2-1 else 2
  let doubled : Forest := .node (O ++ [(S ++ [(y,.node D)]) ++ [(y,.node D)]])
  have dup : expand (bareAt O S y D O.length) i = some doubled := by
    apply (Option.map_injective R4Validity.enc_injective)
    rw [← R4Validity.fs_eq (Closure.std_inL std),Option.map_some]
    have fs := LetterHeight.special B A y H 2 (by decide)
    have len : B.columns.length = O.length := by simp [B,R4Validity.columns,Tree.cols]
    rw [len] at fs
    rw [bareAt,enc_frame,enc_snoc,show [(O.length,Tree.empty)] = [] ++ [(O.length,.empty)] by rfl,
      col_snoc,enc_empty]
    unfold doubled
    rw [enc_snoc,col_snoc,col_snoc]
    exact fs
  have clip : Reach doubled (out O S y D) := by
    apply reach_atom (.expand i std dup)
    unfold doubled out
    rw [show S ++ [(y,Tree.node D),(y,Tree.empty)] =
      (S ++ [(y,.node D)]) ++ [(y,Tree.empty)] by simp]
    simp only [enc_snoc,col_snoc,enc_empty]
    apply R4Prefix.AtomPrefix.inside
    apply R4Prefix.AtomPrefix.columns
    exact List.nil_prefix
  obtain ⟨l,hl⟩ := clip
  exact ⟨i :: l,by simp,by rw [follow,dup]; exact hl⟩

theorem release (std : IsStd (frame O S y (D ++ A :: V)))
    (h : Heads O.length (D ++ A :: V)) : NonemptyReach (frame O S y (D ++ A :: V)) (out O S y D) := by
  have clip := bare_clip std h.last
  suffices p : Reach (frame O S y (D ++ A :: V)) (bareAt O S y D O.length) from
    p.then_pos (last_split (p.std std))
  ·
    cases l : D.length with
    | zero =>
      rw [l,Nat.add_zero] at clip
      exact clip
    | succ k =>
      rw [l,show O.length+(k+1) = O.length+1+k by omega] at clip
      exact chain clip (back h.left (by omega) (clip.std std))

theorem Op.exec (e : Op O.length D A V) (a : Stable O S y)
    (std : IsStd (frame O S y (D ++ [A]))) :
    Reach (frame O S y (D ++ [A])) (frame O S y (D ++ V)) := by
  cases e with
  | erase => rw [List.append_nil]; exact prune_cols std
  | @cut P R c i j n hc hp rows lt =>
    have clip := prune_row (P:=P ++ [pivot O.length D c i]) (A:=R)
      (O:=O) (D:=D) (S:=S) (y:=y) (by simpa using std) (by simp)
    rw [List.append_assoc,List.singleton_append] at clip
    have p := prepare a rows lt (clip.std std)
    exact chain clip (chain p (NonemptyReach.single (expand_frame hc (n+1))).reach)

theorem Move.exec (e : Move O.length X Y) (a : Stable O S y)
    (std : IsStd (frame O S y X)) : Reach (frame O S y X) (frame O S y Y) := by
  cases e with
  | act op => exact op.exec a std

theorem run_exec (e : Run O.length X Y) (a : Stable O S y)
    (std : IsStd (frame O S y X)) : Reach (frame O S y X) (frame O S y Y) := by
  induction e with
  | nil => exact ⟨[],rfl⟩
  | cons e _ ih =>
    have p := e.exec a std
    exact chain p (ih (p.std std))

theorem Move.extend (e : Move O.length X Y) (a : Stable O S y) (h : Heads O.length X)
    (std : IsStd (frame O S y X)) : NonemptyReach (frame O S y X) (out O S y Y) := by
  cases e with
  | @act D A V op =>
    cases op with
    | erase => rw [List.append_nil]; exact release std h
    | @cut P R c i j n hc hp rows lt =>
      have larger := Move.act (Op.cut (R:=R) (n+1) hc hp rows lt)
      have p := larger.exec a std
      have more := larger.heads h
      unfold batch at p more ⊢
      rw [chunks_next,← List.append_assoc] at p more
      exact p.then_pos (release (p.std std) more)

end R5KLowerPrice
