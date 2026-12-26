import R5TRRankRead

/-! Primitive recursive access to grades, parents, and finite history certificates. -/
set_option autoImplicit false
namespace R5TRRank
open BTBMS (Forest Tree)
open BTBMS.Scan BTBMS.Closure
open TBMS.Native R5WCode R4Validity Encodable Denumerable
open R5UpperSeeds
open R4Forest.Histories (value)
open Primrec (fst snd const)

def readCell (t : ℕ) := locate (ofNat Expr t.unpair.1) (ofNat Addr t.unpair.2)
def child (t : ℕ) := encode (readCell t).2
def parent (t : ℕ) := (readCell t).1
def number (i : ℕ) := (address (ofNat Addr i)).col.num 0 + 1
noncomputable def rank (i : ℕ) := grade (ofNat Expr i)

theorem read_pr : Primrec readCell := locate_pr.comp
  ((Primrec.ofNat Expr).comp (fst.comp Primrec.unpair))
  ((Primrec.ofNat Addr).comp (snd.comp Primrec.unpair))

theorem child_pr : Primrec child := Primrec.encode.comp (snd.comp read_pr)
theorem parent_pr : Primrec parent := fst.comp read_pr
theorem rank_pr : Primrec rank := grade_pr.comp (Primrec.ofNat Expr)

theorem number_pr : Primrec number := by
  have a := Primrec.ofNat Addr
  have k := Primrec.list_foldr (h := fun _ z => (z.1.1 + 1) + z.2)
    (fst.comp a) (const 0) (.mk (Primrec.nat_add.comp
      (Primrec.succ.comp (fst.comp (fst.comp snd))) (snd.comp snd)))
  refine (Primrec.succ.comp (Primrec.nat_add.comp k (fst.comp (snd.comp a)))).of_eq ?_
  intro i; simp [number,address,BTBMS.ColAddr.num,List.sum_eq_foldr,List.foldr_map]

theorem read_enc (A : Forest) (i : ℕ) : readCell (Nat.pair (encode (enc A)) i) =
    ((A.entryAt (address (ofNat Addr i))).map cell).getD dummy := by
  rw [readCell,Nat.unpair_pair,ofNat_encode,locate_read]

theorem read_rank (A : Forest) : rank (encode (enc A)) = g A := by
  rw [rank,ofNat_encode,grade_enc]

theorem bound_read {A : Forest} {b : ℕ} (h : Good b A) (i : ℕ) :
    rank (child (Nat.pair (encode (enc A)) i)) ≤ b := by
  rw [child,read_enc]
  cases he : A.entryAt (address (ofNat Addr i)) with
  | none =>
    have z := read_rank Tree.empty
    rw [enc_empty,empty] at z
    exact z.le.trans (Nat.zero_le _)
  | some x => exact (read_rank x.2).le.trans (atEntry h he).1

theorem return_read {A : Forest} {b : ℕ} (h : Good b A) (i j : ℕ) :
    let H := child (Nat.pair (encode (enc A)) i)
    parent (Nat.pair H j) = number i → rank (child (Nat.pair H j)) < rank H := by
  dsimp only [child,parent]
  rw [read_enc]
  cases he : A.entryAt (address (ofNat Addr i)) with
  | none =>
    have z : (none : Option (ℕ × Forest)).map cell = none := rfl
    simp only [z,Option.getD_none,dummy,readCell,Nat.unpair_pair,ofNat_encode,locate_nil,number]
    simp
  | some x =>
    simp only [Option.map_some,Option.getD_some,cell,read_enc,read_rank,number]
    cases hr : x.2.entryAt (address (ofNat Addr j)) with
    | none => simp [dummy]
    | some y =>
      simp only [Option.map_some,Option.getD_some,cell,read_rank,Nat.add_right_cancel_iff]
      intro eq
      exact ((host_iff _ _ _).mp (atEntry h he)).2 _ _ (by rw [←eq]; exact hr)

def name (m i : ℕ) := encode (m,ofNat (List ℕ) i)

def cert (m i x : ℕ) := ((value (name m i)).map (fun F => encode (enc F))) = some x

theorem cert_pr (m : ℕ) : PrimrecRel (cert m) := by
  have k : Primrec (name m) := Primrec.encode.comp ((const m).pair (Primrec.ofNat (List ℕ)))
  have out := Primrec.option_map (g := fun _ w => encode (R5UpperKernel.decode w))
    (R5UpperKernel.value_pr.comp k) (.mk (Primrec.encode.comp (R5UpperKernel.pr_decode.comp snd)))
  refine (Primrec.eq.comp (out.comp fst) (Primrec.option_some.comp snd)).of_eq ?_
  rintro ⟨i,x⟩
  simp only [cert]
  cases value (name m i) <;> simp [R5UpperKernel.decode_pack]

theorem cert_seed (m : ℕ) : cert m (encode ([] : List ℕ)) (start m) := by
  simp [cert,name,value,start,enc_seed]

theorem cert_spec {m i x : ℕ} (h : cert m i x) :
    ∃ A, (ofNat (List ℕ) i).foldlM paperOp (BTBMS.seed m) = some A ∧ x = encode (enc A) := by
  obtain ⟨A,he,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨A,by simpa [name,value] using he,rfl⟩

theorem cert_next {m i x y n : ℕ} (h : cert m i x) (e : move (Nat.pair x n) y) :
    ∃ j, cert m j y := by
  obtain ⟨A,ha,rfl⟩ := cert_spec h
  have hs := std_inL ((isStd_iff_paper A).mpr ⟨m,_,ha⟩)
  rw [move,Nat.unpair_pair,ofNat_encode,fs_eq hs] at e
  obtain ⟨ne,hb⟩ := e
  obtain ⟨B,he,hy⟩ := Option.map_eq_some_iff.mp hb
  have nz : A ≠ Tree.empty := by rintro rfl; exact ne enc_empty
  rw [expand_eq_paperOp nz hs.1 hs.2.1] at he
  refine ⟨encode (ofNat (List ℕ) i ++ [n]),?_⟩
  simp [cert,name,value,List.foldlM_append,ha,he,hy]
  exact (pack_unpack y).1

theorem cert_sound {m i x : ℕ} (h : cert m i x) (a r : ℕ) :
    let H := child (Nat.pair x a)
    rank H ≤ m-1 ∧ (parent (Nat.pair H r) = number a → rank (child (Nat.pair H r)) < rank H) := by
  obtain ⟨A,ha,rfl⟩ := cert_spec h
  exact ⟨bound_read (ceiling m _ ha) a,return_read (ceiling m _ ha) a r⟩

end R5TRRank
