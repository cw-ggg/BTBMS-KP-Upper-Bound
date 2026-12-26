import R5TRCapStepTrace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3200
namespace R5TRCapStep
open BTBMS BTBMS.Scan BTBMS.Closure R5TRTrack R5TRSplit R5TRPhysicalCover R5TRReadback R5TRLastWord
open R4Validity (enc col)
open Encodable Denumerable
open TBMS.Native (Expr)
noncomputable section
open scoped R5WCode
open R5TRNeighbors (raised mapped)

abbrev token (l : List ℕ) (i : ℕ) := l[i]?.getD 0

theorem padding (xs : List ℕ) (n i : ℕ) : token (xs ++ List.replicate n 0) i = token xs i := by
  unfold token
  by_cases lt : i < xs.length
  · rw [List.getElem?_append_left lt]
  rw [List.getElem?_append_right (not_lt.mp lt),List.getElem?_replicate,List.getElem?_eq_none (not_lt.mp lt)]
  split <;> rfl

def select (X V : List ℕ) (n m dep : ℕ) : List ℕ × List ℕ :=
  let l := m + 1 - (n + 2*dep)
  (V.take l,V.drop (l+X.tail.length))

theorem point {X V : List ℕ} {P : ℕ → List ℕ} {p d dep : ℕ} (t : Trace X V P p d dep)
    (pos : 0 < dep) (m i : ℕ) :
    let z := select X V (P 0).length (P 1).length dep
    let l := z.1.length
    z.1 ++ X.tail ++ z.2 = V ∧
    (token (P 0) i ≠ 0 → token V i = token (P 0) i) ∧
    (i < l → token V i = token (P (m+1)) i) ∧
    token (P (m+1)) (l+i) = raised (p+1) d (token (P m) (i+1)) := by
  obtain ⟨u,w,v,rfl,init,next⟩ := t
  have off : (P 1).length + 1 - ((P 0).length + 2*dep) = (u ++ w).length := by
    rw [next 0,init]
    simp only [List.length_append,List.length_map,List.length_tail,List.length_replicate]
    omega
  dsimp only [select]
  rw [off,List.append_assoc (u ++ w),List.take_left,←List.append_assoc (u ++ w),
    ←List.length_append,List.drop_left]
  refine ⟨rfl,?_,?_,?_⟩
  · rw [init,padding]
    intro ne
    have lt : i < u.length := by
      by_contra! b
      rw [token,List.getElem?_eq_none b] at ne
      exact ne rfl
    simp only [token,List.append_assoc,List.getElem?_append_left lt]
  · intro lt
    rw [next m,padding,token,token,List.append_assoc (u ++ w),List.getElem?_append_left lt,
      List.getElem?_append_left lt]
  rw [next m,padding,token,token,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getElem?_map,List.getElem?_tail]
  cases (P m)[i+1]? <;> rfl

open Primrec (fst snd const)

theorem pr_select : Primrec (fun z : ℕ × ℕ × ℕ × ℕ × ℕ =>
    select (tapes z.1).1 (tapes z.2.1).1 (tapes z.2.2.1).1.length (tapes z.2.2.2.1).1.length z.2.2.2.2) := by
  have x := pr_tape.comp (fst (α:=ℕ) (β:=ℕ × ℕ × ℕ × ℕ))
  have v := pr_tape.comp (fst.comp (snd (α:=ℕ) (β:=ℕ × ℕ × ℕ × ℕ)))
  have n := Primrec.list_length.comp (pr_tape.comp (fst.comp (snd.comp (snd (α:=ℕ) (β:=ℕ × ℕ × ℕ × ℕ)))))
  have m := Primrec.list_length.comp (pr_tape.comp (fst.comp (snd.comp (snd.comp (snd (α:=ℕ) (β:=ℕ × ℕ × ℕ × ℕ))))))
  have l := Primrec.nat_sub.comp (Primrec.succ.comp m) (Primrec.nat_add.comp n
    (Primrec.nat_mul.comp (const 2) (snd.comp (snd.comp (snd.comp snd)))))
  exact (Primrec.list_take.comp l v).pair (Primrec.list_drop.comp
    (Primrec.nat_add.comp l (Primrec.list_length.comp (Primrec.list_tail.comp x))) v)
end
end R5TRCapStep
