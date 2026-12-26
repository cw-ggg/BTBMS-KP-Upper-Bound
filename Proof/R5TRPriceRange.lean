import R5TRSplitReturn
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5TRPrice
open R5TRTrack R5WCode TBMS.Native Encodable Denumerable
open Primrec (fst snd const)
noncomputable section

/-- A primitive recursive search bound on codes of all physical columns,
including columns in heights at arbitrary depth. -/
def cap (n : ℕ) : ℕ := Nat.rec 0 (fun i k => Nat.pair (Nat.pair (i+1) (i+1)) k + 1) n

theorem pr_cap : Primrec cap := by
  have i := Primrec.succ.comp (fst.comp (snd (α:=ℕ) (β:=ℕ × ℕ)))
  exact Primrec.nat_rec' (h:=fun (_ : ℕ) p => Nat.pair (Nat.pair (p.1+1) (p.1+1)) p.2 + 1)
    Primrec.id (const 0) (.mk (Primrec.succ.comp (Primrec₂.natPair.comp
      (Primrec₂.natPair.comp i i) (snd.comp snd))))

theorem capMono : Monotone cap := monotone_nat_of_le_succ fun i =>
  (Nat.right_le_pair (Nat.pair (i+1) (i+1)) (cap i)).trans (Nat.le_succ _)

theorem pairMono {a b i j : ℕ} (h : a ≤ i) (k : b ≤ j) : Nat.pair a b ≤ Nat.pair i j :=
  (show StrictMono (fun x => Nat.pair x b) from fun _ _ e => Nat.pair_lt_pair_left b e).monotone h
    |>.trans ((show StrictMono (Nat.pair i) from fun _ _ e => Nat.pair_lt_pair_right i e).monotone k)

theorem colsBound : ∀ x : Expr, x.columns.length ≤ ec x
  | .nil => le_rfl
  | .snoc x c => by
    rw [Expr.columns,List.length_append,List.length_singleton,ec]
    exact Nat.succ_le_succ ((colsBound x).trans (Nat.left_le_pair _ _))

theorem rowBound : ∀ c : Column, c.entries.length ≤ cc c
  | .nil => le_rfl
  | .snoc c k h => by
    rw [Column.entries,List.length_append,List.length_singleton,cc]
    exact Nat.succ_le_succ ((rowBound c).trans (Nat.left_le_pair _ _))

theorem routeBound {x y : Expr} {p : Route} (h : inside x p = some y) :
    encode p ≤ cap (ec x) ∧ ec y ≤ ec x := by
  induction p generalizing x with
  | nil =>
    change some x = some y at h
    cases h
    exact ⟨Nat.zero_le _,le_rfl⟩
  | cons z p ih =>
    have miss : List.foldl (fun (o : Option Expr) z => o.bind fun b =>
        (lookup b z).map Prod.snd) none p = none := by
      clear h ih
      induction p with
      | nil => rfl
      | cons a l t => exact t
    unfold lookup at miss
    simp only [inside,List.foldl_cons,Option.bind_some,lookup] at h
    cases u : x.columns[z.1]? with
    | none => simp only [u,Option.bind_none,Option.map_none,miss,reduceCtorEq] at h
    | some c =>
      simp only [u,Option.bind_some] at h
      cases v : c.entries[z.2]? with
      | none => simp only [v,Option.map_none,miss,reduceCtorEq] at h
      | some e =>
        simp only [v,Option.map_some] at h
        have a := lt_column x c (List.mem_of_getElem? u)
        have b := lt_entry c e (List.mem_of_getElem? v)
        have i := (List.getElem?_eq_some_iff.mp u).choose.trans_le (colsBound x)
        have j := (List.getElem?_eq_some_iff.mp v).choose.trans_le (rowBound c)
        obtain ⟨l,r⟩ := ih (x:=e.2) h
        refine ⟨?_,r.trans (b.trans a).le⟩
        rw [encode_list_cons]
        obtain ⟨n,t⟩ : ∃ n, ec x = n+1 := ⟨ec x - 1,by omega⟩
        rw [t]
        exact Nat.succ_le_succ (pairMono (pairMono (show z.1 ≤ n+1 by omega)
          (show z.2 ≤ n+1 by omega)) (l.trans (capMono (by omega))))

def addresses (x : Expr) := List.range (Nat.pair (cap (ec x)) (ec x) + 1)

theorem pr_addresses : Primrec addresses :=
  Primrec.list_range.comp (Primrec.succ.comp (Primrec₂.natPair.comp
    (pr_cap.comp Primrec.encode) Primrec.encode))

theorem covered {x : Expr} {a : R5TRTrack.Addr} {c : Column} (e : column x a = some c) :
    encode a ∈ addresses x := by
  obtain ⟨y,r,h⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨k,l⟩ := routeBound r
  have j := (List.getElem?_eq_some_iff.mp h).choose.trans_le ((colsBound y).trans l)
  exact List.mem_range.mpr (Nat.lt_succ_of_le (pairMono k j.le))

end
end R5TRPrice
