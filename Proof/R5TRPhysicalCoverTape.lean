import R5TRPhysicalCoverScene
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5TRPhysicalCover
open TBMS.Native R5WCode Encodable Denumerable R5TRTrack R5TRSplit R5TRReadback R5TRLastWord
open Primrec (fst snd const)
noncomputable section
abbrev tapeOf (H : Expr) := (tapes (encode H)).1

theorem lowerSlot {c : Column} {h p j : ℕ} {H : Expr} (le : j ≤ h)
    (e : c.entries[h]? = some (p,H)) : tapeOf H <:+: spool (c.entries.drop j) := by
  obtain ⟨pre,post,eq⟩ := List.append_of_mem (List.mem_of_getElem?
    (show (c.entries.drop j)[h-j]? = some (p,H) by rwa [List.getElem?_drop,Nat.add_sub_of_le le]))
  refine ⟨spool pre ++ [p+2],0 :: spool post,?_⟩
  simp [eq,spool,tapeOf]

theorem lowerLevel {X H : Expr} {i j p : ℕ}
    (e : lookup X (i,j) = some (p,H)) : tapeOf H <:+: tapeOf X := by
  obtain ⟨c,get,atH⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨pre,post,eq⟩ := List.append_of_mem (List.mem_of_getElem? get)
  obtain ⟨a,b,inside⟩ := lowerSlot (Nat.zero_le _) atH
  rw [List.drop_zero] at inside
  refine ⟨flat pre ++ 1 :: a,b ++ 0 :: flat post,?_⟩
  conv_rhs => rw [tapeOf,flatten,eq]
  simp [flat,spooled,←inside]

theorem below {X H : Expr} {l : Route} (e : inside X l = some H) : tapeOf H <:+: tapeOf X := by
  induction l generalizing X with
  | nil => cases e; exact List.infix_refl _
  | cons a l ih =>
    rw [inside,List.foldl_cons,Option.bind_some] at e
    cases g : lookup X a with
    | none =>
      rw [g,Option.map_none] at e
      clear ih
      induction l <;> simp_all
    | some v =>
      rw [g,Option.map_some] at e
      exact (ih e).trans (lowerLevel g)

theorem tipRest {X : Expr} {i : ℕ} {c : Column} (j l : ℕ) (v : X.columns[i]? = some c) :
    (tapeOf (spliceRoot c j (portion X (i+1) l))).tail <:+: tapeOf X := by
  have pos := (List.getElem?_eq_some_iff.mp v).1
  have rest := List.drop_eq_getElem_cons pos
  rw [(List.getElem?_eq_some_iff.mp v).choose_spec] at rest
  have rows : X.columns = X.columns.take i ++ c :: X.columns.drop (i+1) := by
    rw [←rest,List.take_append_drop]
  have split : X.columns.drop (i+1) = (portion X (i+1) l).columns ++ (X.columns.drop (i+1)).drop (l-(i+1)) := by
    rw [portion,TBMSY.Band.list_columns,List.drop_take, List.take_append_drop]
  have body : spool c.entries = spool (c.entries.take j) ++ spool (c.entries.drop j) := by
    simp only [spool,←List.flatMap_append,List.take_append_drop]
  refine ⟨flat (X.columns.take i) ++ 1 :: spool (c.entries.take j),
    flat ((X.columns.drop (i+1)).drop (l-(i+1))),?_⟩
  unfold tapeOf
  rw [tape,List.tail_cons,flatten,flatten]
  conv_rhs => rw [rows]
  simp only [flat,List.flatMap_append,List.flatMap_cons,spooled,body]
  conv_rhs => rw [split,List.flatMap_append]
  simp

open R5TRAlignment (nest)

theorem embedded {x : Expr} {a b : R5TRTrack.Addr} {h j p : ℕ} {H : Expr} {c C : Column}
    (i l : ℕ) (B : Expr) (e : slot x (a,h) = some (p,H)) (le : j ≤ h)
    (s : column x (nest (a,h) b) = some c) (t : column x a = some C) :
    let X := (inside x (nest (a,h) b).1).getD Expr.nil
    (tapeOf (spliceRoot c i (portion X (b.2+1) l))).tail <:+: tapeOf (spliceRoot C j B) := by
  have r : C.entries[h]? = some (p,H) := by simpa [slot,t] using e
  have locate : inside x (nest (a,h) b).1 = inside H b.1 := by
    obtain ⟨Y,u,v⟩ := Option.bind_eq_some_iff.mp t
    have hit : lookup Y (a.2,h) = some (p,H) := by simp [lookup,v,r]
    simp only [nest,inside,List.foldl_append,List.foldl_cons]
    unfold inside at u
    rw [u,Option.bind_some,hit,Option.map_some]
  obtain ⟨Z,get,g⟩ := Option.bind_eq_some_iff.mp s
  dsimp only
  rw [get,Option.getD_some]
  have body := (tipRest i l g).trans (below (locate.symm.trans get))
  refine (body.trans (lowerSlot le r)).trans ?_
  refine ⟨[1],0 :: tapeOf B,?_⟩
  unfold tapeOf
  rw [tape]
  rfl

theorem pr_join : Primrec (fun z : (List ℕ × List ℕ) × ℕ =>
    z.1.1 ++ (tapes z.2).1.tail ++ z.1.2) :=
  Primrec.list_append.comp (Primrec.list_append.comp (fst.comp fst)
    (Primrec.list_tail.comp (fst.comp (pr_tapes.comp snd)))) (snd.comp fst)
theorem pr_tape : Primrec (fun z => (tapes z).1) := fst.comp pr_tapes
end
end R5TRPhysicalCover
