import R5TRPhysicalCoverNative
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5TRPhysicalCover
open R5TRTrack R5WCode TBMS.Native Encodable Denumerable
open Primrec (fst snd const)
open R4Validity (enc)
noncomputable section

abbrev Input := Expr × R5TRTrack.Addr × ℕ × ℕ

def closeAt (x : Expr) (i j p : ℕ) (H : Expr) : Expr :=
  let row := x.columns[i]?.getD Column.nil
  (Expr.ofColumns (x.columns.take i)).snoc ((Column.ofEntries (row.entries.take j)).snoc p H)

def cap (k p t : ℕ) (r : Route) : Expr → Expr :=
  r.foldr (fun a next x =>
    let h := (lookup x a).getD (0,.nil)
    closeAt x a.1 a.2 h.1 (next h.2)) (fun x => closeAt x t k (p+1) .nil)

theorem cap_cons (k p t : ℕ) (a : ℕ × ℕ) (r : Route) (x : Expr) :
    cap k p t (a :: r) x =
      let h := (lookup x a).getD (0,.nil)
      closeAt x a.1 a.2 h.1 (cap k p t r h.2) := rfl

def literal (z : Input) := cap z.2.2.1 z.2.2.2 z.2.1.2 z.2.1.1 z.1

def topStep (z : Input) := z.2.1.1.head?.getD (0,0)

def inner (z : Input) := (lookup z.1 (topStep z)).getD (0,.nil)

def descend (z : Input) : Input := ((inner z).2,(z.2.1.1.tail,z.2.1.2),z.2.2)

def restore (z : Input) (h : Expr) :=
  if z.2.1.1 = [] then closeAt z.1 z.2.1.2 z.2.2.1 (z.2.2.2+1) .nil
  else closeAt z.1 (topStep z).1 (topStep z).2 (inner z).1 h

theorem pr_close {α : Type} [Primcodable α] {x H : α → Expr} {i j p : α → ℕ}
    (a : Primrec x) (b : Primrec i) (c : Primrec j) (d : Primrec p) (e : Primrec H) :
    Primrec (fun u => closeAt (x u) (i u) (j u) (p u) (H u)) := by
  have s := pr_columns.comp a
  have w := pr_entries.comp (pr_source.comp (a.pair b))
  exact pr_snoc.comp (pr_ofColumns.comp (Primrec.list_take.comp b s))
    (pr_csnoc.comp (pr_ofEntries.comp (Primrec.list_take.comp c w)) (d.pair e))

theorem pr_literal : Primrec literal := by
  letI : Inhabited Expr := ⟨.nil⟩
  have l : Primrec (fun z : Input => z.2.1.1) := fst.comp (fst.comp snd)
  have a : Primrec topStep := Primrec.option_getD.comp (Primrec.list_head?.comp l) (const (0,0))
  have h : Primrec inner := Primrec.option_getD.comp (pr_lookup.comp fst a) (const (0,Expr.nil))
  have g : Primrec descend := (snd.comp h).pair (((Primrec.list_tail.comp l).pair
    (snd.comp (fst.comp snd))).pair (snd.comp snd))
  have u : Primrec₂ restore := by
    let v := @fst Input Expr _ _
    have q := snd.comp (snd.comp v)
    exact .mk (Primrec.ite (Primrec.eq.comp (l.comp v) (const []))
      (pr_close (fst.comp v) (snd.comp (fst.comp (snd.comp v))) (fst.comp q)
        (Primrec.succ.comp (snd.comp q)) (const Expr.nil))
      (pr_close (fst.comp v) (fst.comp (a.comp v)) (snd.comp (a.comp v))
        (fst.comp (h.comp v)) snd))
  refine pr_chain _ _ _ _ (Primrec.list_length.comp l) g u ?_
  rintro ⟨x,⟨_ | ⟨y,t⟩,j⟩,k,p⟩ b eq
  · rfl
  rw [eq (Nat.lt_succ_self _)]
  rfl

open BTBMS.Closure

theorem close_enc (l : List BTBMS.Column) (i j p : ℕ) (H : BTBMS.Forest) :
    closeAt (enc (.node l)) i j (p+1) (enc H) =
      enc (.node (l.take i ++ [(l.getD i []).take j ++ [(p,H)]])) := by
  rw [R4Validity.enc_snoc,R4Validity.col_snoc,R4Validity.enc_node (l.take i)]
  unfold closeAt
  rw [R4Validity.columns,BTBMS.Tree.cols,←List.map_take,List.getElem?_map,List.getD_eq_getElem?_getD]
  cases l[i]? with
  | none => simp [Column.entries,R4Validity.col]
  | some row => simp only [Option.map_some,Option.getD_some,R4Validity.entries,←List.map_take]; rfl

theorem cap_enc (k p t : ℕ) (r : Route) (E : BTBMS.Forest)
    (live : (E.colAt ⟨r,t⟩).isSome) : cap k p t r (enc E) = enc (litCapAux k p r t E) := by
  induction r generalizing E with
  | nil =>
    obtain ⟨l⟩ := E
    rw [cap,List.foldr_nil,←R4Validity.enc_empty,close_enc]; rfl
  | cons a r ih =>
    obtain ⟨l⟩ := E
    obtain ⟨i,j⟩ := a
    simp only [BTBMS.Tree.colAt,BTBMS.Tree.forestAt,BTBMS.Tree.cols] at live
    cases h : l[i]? with
    | none => simp [h] at live
    | some L =>
      cases g : L[j]? with
      | none => simp [h,g] at live
      | some v =>
        obtain ⟨q,J⟩ := v
        simp only [h,g,Option.bind_some] at live
        rw [cap_cons]
        simp only [lookup,R4Validity.columns,BTBMS.Tree.cols,List.getElem?_map,h,Option.map_some,
          Option.bind_some,R4Validity.entries,g,Option.getD_some,R4Validity.cell]
        rw [ih J live,close_enc,litCapAux_cons _ _ _ _ _ _ _
          (by rw [List.getD_eq_getElem?_getD,h]; exact g)]
end
end R5TRPhysicalCover
