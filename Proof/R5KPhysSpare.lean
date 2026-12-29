import R5KPhysPending
import R4HistoryBound

/-! Preserve one spare bare head on the final strict move. -/
set_option autoImplicit false
namespace QB.History.Phys
open BTBMS
open R4Validity (enc enc_snoc col_snoc enc_empty)
open KCheck.UnderK.Second (bare)
variable {O : List Column} {S : Column} {y c n m u : Nat} {P U V W : Word Nat} {r : Row Nat}
  {e v w : F}

theorem Reach.trans (a : Reach e v) (b : Reach v w) : Reach e w := by
  obtain ⟨l,h⟩ := a
  obtain ⟨k,g⟩ := b
  exact ⟨l ++ k,by rw [follow_append,h]; exact g⟩

def singleControl (O : List Column) (S : Column) (y : Nat) (P : Word Nat) (p : Option Nat) :=
  frame O S y ((height O.length P).cols ++ [control [] (left O.length p)])

def withBare (O : List Column) (S : Column) (y : Nat) (P : Word Nat) : F :=
  .node (O ++ [S ++ [(y,height O.length P),(y,.empty)]])

theorem cut_head (he : IsStd (inside O S y (P ++ r :: W))) :
    Reach (inside O S y (P ++ r :: W)) (singleControl O S y P r.first) := by
  apply reach_atom he
  rw [singleControl,enc_frame,enc_snoc,inside,enc_frame]
  apply R4Prefix.AtomPrefix.inside
  apply R4Prefix.AtomPrefix.trans (y:=(enc (height O.length P)).snoc (R4Validity.col (col O.length r)))
  · apply R4Prefix.AtomPrefix.heads
    · simp [R4Validity.col_nil,control]
    · rw [R4Validity.entries,R4Validity.entries]
      exact ⟨[R4Validity.cell (right O.length r.second,.empty)],rfl⟩
  · apply R4Prefix.AtomPrefix.columns
    refine ⟨(W.map (col O.length)).map R4Validity.col,?_⟩
    simp [R4Validity.columns,height,Tree.cols,TBMS.Native.Expr.columns]

theorem return_owner (hp : Valid P) (hs : Supported (· < O.length) P)
    (hc : c < P.length+1) (he : IsStd (prepared O S y P [] c)) :
    Reach (prepared O S y P [] c) (singleControl O S y P none) := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    have h : c < (root :: P).length := hc
    let d := (root :: P)[c]
    have hd : (root :: P)[c]? = some d := List.getElem?_eq_getElem h
    have step := NonemptyReach.single (expand_first (O:=O) (S:=S) (y:=y) hp hs hd 0)
    obtain ⟨t,e⟩ := cut_starts P c d 0
    rw [e] at step
    have lower := step.reach.trans (cut_head (step.reach.std he))
    cases eq : d.first with
    | none => rw [eq] at lower; exact lower
    | some i =>
      have hi : i < c := (donor hp hd).early.1 _ eq
      rw [eq] at lower
      exact lower.trans (ih i hi (by omega) (lower.std he))

theorem special_bare (he : IsStd (singleControl O S y P none)) :
    NonemptyReach (singleControl O S y P none) (withBare O S y P) := by
  let B := enc (.node O)
  let H := enc (height O.length P)
  let A := R4Validity.col S
  let i := if A = .nil then 2-1 else 2
  let doubled : F := .node (O ++ [(S ++ [(y,height O.length P)]) ++ [(y,height O.length P)]])
  have dup : expand (singleControl O S y P none) i = some doubled := by
    apply (Option.map_injective R4Validity.enc_injective)
    rw [← R4Validity.fs_eq (Closure.std_inL he),Option.map_some]
    have fs := LetterHeight.special B A y H 2 (by decide)
    have len : B.columns.length = O.length := by simp [B,R4Validity.columns,Tree.cols]
    rw [len] at fs
    rw [singleControl,enc_frame,enc_snoc,control,col_snoc,enc_empty,left]
    unfold doubled
    rw [enc_snoc,col_snoc,col_snoc]
    exact fs
  have clip : Reach doubled (withBare O S y P) := by
    apply reach_atom (.expand i he dup)
    unfold doubled withBare
    rw [show S ++ [(y,height O.length P),(y,Tree.empty)] =
      (S ++ [(y,height O.length P)]) ++ [(y,Tree.empty)] by simp]
    simp only [enc_snoc,col_snoc,enc_empty]
    apply R4Prefix.AtomPrefix.inside
    apply R4Prefix.AtomPrefix.columns
    exact List.nil_prefix
  obtain ⟨l,hl⟩ := clip
  exact ⟨i :: l,by simp,by rw [follow,dup]; exact hl⟩

theorem spare_of_extension (hv : Valid (V ++ r :: W)) (hs : Supported (· < O.length) V)
    (he : IsStd (inside O S y (V ++ r :: W))) :
    NonemptyReach (inside O S y (V ++ r :: W)) (withBare O S y V) := by
  have hl := cut_head he
  have ho : Reach (inside O S y (V ++ r :: W)) (singleControl O S y V none) := by
    cases eq : r.first with
    | none => rw [eq] at hl; exact hl
    | some c =>
      obtain ⟨hp,hr⟩ := shaped_append.mp hv
      have hc : c < V.length+1 := by
        rw [Nat.add_comm] at hr
        exact (hr.1.early.1 c eq)
      rw [eq] at hl
      exact hl.trans (return_owner hp hs hc (hl.std he))
  exact ho.then_pos (special_bare (ho.std he))

private theorem more_cut (P : Word Nat) (c : Nat) (r : Row Nat) (n : Nat) :
    ∃ d t, P ++ cut P c r (n+1) = (P ++ cut P c r n) ++ d :: t := by
  have hp : cut P c r n <+: cut P c r (n+1) := blocks_prefix _ _ _ (Nat.le_succ _) _
  obtain ⟨t,ht⟩ := hp
  cases t with
  | nil =>
    have e := congrArg List.length ht
    simp only [List.append_nil,cut,blocks_length] at e
    rw [Nat.succ_mul (n+1)] at e
    omega
  | cons d t => exact ⟨d,t,by rw [← ht,List.append_assoc]⟩

theorem Stable.extend_step (a : Stable O S y) (step : Step NLT (· < O.length) U V)
    (hu : Valid U) (su : Supported (· < O.length) U) (he : IsStd (inside O S y U)) :
    ∃ r t, Valid (V ++ r :: t) ∧ Reach (inside O S y U) (inside O S y (V ++ r :: t)) := by
  cases step with
  | @act P r t act =>
    cases act with
    | erase => rw [List.append_nil]; exact ⟨r,[],hu,[],rfl⟩
    | @first c d q n hd =>
      obtain ⟨b,t,eq⟩ := more_cut P c d n
      have big : Step NLT (· < O.length) (P ++ [⟨some c,q⟩]) (P ++ cut P c d (n+1)) :=
        .act (.first q (n+1) hd)
      exact ⟨b,t,eq ▸ big.valid hu, by rw [← eq]; exact (realize_step a.pending big hu su he).reach⟩
    | @second c d p n hd =>
      obtain ⟨b,t,eq⟩ := more_cut P c ⟨some p,d.second⟩ n
      have big : Step NLT (· < O.length) (P ++ [⟨some p,.pos c⟩])
          (P ++ cut P c ⟨some p,d.second⟩ (n+1)) := .act (.second p (n+1) hd)
      exact ⟨b,t,eq ▸ big.valid hu, by rw [← eq]; exact (realize_step a.pending big hu su he).reach⟩
    | @write x q p hx allow =>
      refine ⟨atom p x,[],?_,?_⟩
      · apply valid_last.mpr
        have first := valid_last.mp hu
        have ok : Fits (P.length+1) (atom p x) := ⟨first.2.1,by simp [atom]⟩
        have g : Step NLT (· < O.length) (P ++ [⟨some p,q⟩]) (P ++ [atom p x,atom p x]) :=
          .act (.write p hx allow)
        exact ⟨g.valid hu,ok.later (by simp)⟩
      · rw [List.append_assoc]
        exact (a.write hu su he hx allow 1).reach

theorem Stable.spare_step (a : Stable O S y) (step : Step NLT (· < O.length) U V)
    (hu : Valid U) (su : Supported (· < O.length) U) (he : IsStd (inside O S y U)) :
    NonemptyReach (inside O S y U) (withBare O S y V) := by
  obtain ⟨r,t,hv,p⟩ := a.extend_step step hu su he
  exact p.then_pos (spare_of_extension hv (run_supported step.run su) (p.std he))

theorem Stable.lower_spare (a : Stable O S y) (g : Generated NLT n U) (h : Generated NLT m V)
    (su : Supported (· < O.length) U) (sv : Supported (· < u) V)
    (here : Supported (· < O.length) V) (he : IsStd (inside O S y U))
    (lt : keyCmp (relKey u (height u V)) (relKey O.length (height O.length U)) = .lt) :
    NonemptyReach (inside O S y U) (withBare O S y V) := by
  obtain ⟨T,p,s⟩ := (lower_key g h su sv).mp lt
  have hu := run_valid g (valid_Z _)
  have path := run_mono p here
  have pre := realize_run a.pending path hu su he
  exact pre.then_pos (a.spare_step (s.mono here) (run_valid path hu)
    (run_supported path su) (pre.std he))

theorem block_spare (n : Nat) :
    NonemptyReach (inside [[]] [] 0 (Z (n+1))) (withBare [[]] [] 0 (Z n)) := by
  apply seed_stable.spare_step _ (valid_Z _) (fun x h => False.elim (invisible_Z _ x h))
    (std_block _)
  rw [Z,Z,List.range_succ,List.map_append,List.map_singleton]
  simpa [Z] using (Step.act (lt:=NLT) (A:=(· < 1)) (P:=Z n) (.erase ⟨some (n+1),.pos 0⟩))

#print axioms Stable.lower_spare
#print axioms block_spare
end QB.History.Phys
