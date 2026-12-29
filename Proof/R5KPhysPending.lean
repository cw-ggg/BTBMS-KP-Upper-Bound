import R5KPhysWrite

/-! The ordinary last-column cut supplies the second identical labeled row.
All execution addresses use the original zero-based `BTBMS.expand`. -/
set_option autoImplicit false
namespace QB.History.Phys
open BTBMS
open R4Validity (enc)
open KCheck.UnderK.Second (bare two)
variable {O : List Column} {S : Column} {y p x u c n m : Nat} {q : Second Nat}
  {P U V : Word Nat}

theorem starts_height (u : Nat) (P : Word Nat) : R4Lower.Starts (enc (height u P)) (u+1) := by
  rw [R4Lower.Starts,R4Validity.columns,height,Tree.cols,List.map_cons,List.map_cons]
  exact ⟨_,_,_,[_],rfl,R4Validity.entries _⟩

theorem enc_col (u : Nat) (r : Row Nat) : R4Validity.col (col u r) =
    two (left u r.first+1) (right u r.second+1) := by
  simp [col,R4Validity.col,R4Validity.cell,R4Validity.enc_empty]
  rfl

theorem enc_prepared (O : List Column) (S : Column) (y : Nat) (P : Word Nat) (c : Nat) :
    enc (prepared O S y P [] c) = (rawFrame O S y).put
      ((enc (height O.length P)).snoc (bare (O.length+1+c+1))) := by
  rw [prepared,enc_frame,R4Validity.enc_snoc,control,R4Validity.col_snoc,R4Validity.enc_empty]
  rfl

theorem enc_height_snoc (u : Nat) (P : Word Nat) (r : Row Nat) :
    enc (height u (P ++ [r])) = (enc (height u P)).snoc (R4Validity.col (col u r)) := by
  simp only [height,← List.cons_append,List.map_append,List.map_singleton,R4Validity.enc_snoc]

theorem Stable.ready (a : Stable O S y)
    (su : Supported (· < O.length) (P ++ [⟨some p,q⟩]))
    (he : IsStd (inside O S y (P ++ [⟨some p,q⟩]))) (hx : x < O.length) (allow : Allows NLT q x) :
    Reach (inside O S y (P ++ [⟨some p,q⟩]))
      (prepared O S y (P ++ [atom p x]) [] (P.length+1)) := by
  have le : right O.length q ≤ O.length ∧ x < right O.length q := by
    cases q with
    | star => exact ⟨le_rfl,hx⟩
    | label z => exact ⟨(su z ⟨_,List.mem_append_right _ List.mem_cons_self,rfl⟩).le,allow⟩
    | pos => contradiction
  apply reach_of_raw he
  have g := R4Validity.generated_of_std he
  rw [enc_inside_snoc,enc_col] at g ⊢
  rw [enc_prepared,enc_height_snoc,enc_col]
  have er : O.length+1+(P.length+1)+1 = Splice.atRow O.length (enc (height O.length P)) := by
    simp [Splice.atRow,R4Lower.addr,R4Validity.columns,height,Tree.cols]
  rw [er]
  exact Splice.prepare_copy (p:=O.length+1+p+1) (R4Prefix.Archive.cap g _) a
    (starts_height _ _) .refl le.1 le.2

theorem repeat_last {r : Row Nat} (hv : Valid (P ++ [r])) (hs : Supported (· < O.length) (P ++ [r]))
    (n : Nat) : expand (prepared O S y (P ++ [r]) [] (P.length+1)) (n+1) =
      some (inside O S y (P ++ [r] ++ List.replicate (n+1) r)) := by
  have hd : (root :: (P ++ [r]))[P.length+1]? = some r := List.getElem?_concat_length (l:=root :: P)
  rw [expand_first hv hs hd]
  have hr := (valid_last.mp hv).2
  have fixed : ∀ i m, blocks (copyAt (P.length+1) 1) r [] i m = List.replicate m r := by
    intro i m
    induction m generalizing i with
    | zero => rfl
    | succ m ih => rw [blocks,fixed_copy hr, List.map_nil, List.nil_append,ih,List.replicate_succ]
  simp [cut,fixed]

theorem Stable.write (a : Stable O S y) (hv : Valid (P ++ [⟨some p,q⟩]))
    (su : Supported (· < O.length) (P ++ [⟨some p,q⟩]))
    (he : IsStd (inside O S y (P ++ [⟨some p,q⟩]))) (hx : x < O.length) (allow : Allows NLT q x)
    (n : Nat) : NonemptyReach (inside O S y (P ++ [⟨some p,q⟩]))
      (inside O S y (P ++ List.replicate (n+2) (atom p x))) := by
  have hv' : Valid (P ++ [atom p x]) := by
    obtain ⟨vp,hp⟩ := valid_last.mp hv
    exact valid_last.mpr ⟨vp,hp.1,by simp [atom]⟩
  have hs' : Supported (· < O.length) (P ++ [atom p x]) := by
    intro z hz
    rcases visible_append.mp hz with hz | hz
    · exact su z (visible_append.mpr (.inl hz))
    · simp [Visible,atom] at hz
      exact hz ▸ hx
  apply (a.ready su he hx allow).then_pos
  apply NonemptyReach.single (i:=n+1)
  rw [repeat_last hv' hs',List.append_assoc,List.singleton_append,← List.replicate_succ]

theorem Stable.pending (a : Stable O S y) : Pending O S y where
  trim _ _ _ _ _ he := trim_native he
  write _ _ _ _ hv su he hx allow := a.write hv su he hx allow 0

theorem seed_pending : Pending [[]] [] 0 := seed_stable.pending

theorem Stable.lower (a : Stable O S y) (g : Generated NLT n U) (h : Generated NLT m V)
    (su : Supported (· < O.length) U) (sv : Supported (· < u) V)
    (here : Supported (· < O.length) V) (he : IsStd (inside O S y U))
    (lt : keyCmp (relKey u (height u V)) (relKey O.length (height O.length U)) = .lt) :
    NonemptyReach (inside O S y U) (inside O S y V) :=
  realize_lower a.pending g h su sv here he lt

theorem seed_address (h : Generated NLT n U) (hs : Supported (· < 1) U) :
    ∃ l, follow (seed 3) (addr ++ n :: l) = some (inside [[]] [] 0 U) := by
  obtain ⟨l,g⟩ := realize_run seed_pending ((exact_support natLinear h).mpr hs)
    (valid_Z _) (fun x hx => False.elim (invisible_Z _ x hx)) (std_block n)
  exact ⟨l,by rw [follow_append,address,Option.bind_some,follow,child,Option.bind_some,g]⟩

#print axioms Stable.pending
#print axioms Stable.lower
#print axioms seed_address
end QB.History.Phys
