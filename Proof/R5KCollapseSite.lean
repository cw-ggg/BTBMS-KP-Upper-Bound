import R5KCollapseGraph

/-! The physical gap and the semantic gap generally have different lengths. -/
set_option autoImplicit false
namespace R5KCollapse.Turn
open QB QB.History QB.History.Phys Price
variable {G H : Stage} {z w : Site} {j a i : ℕ} {p : Price} (r : Turn G H)

def right (z : Site) (j : ℕ) := shift (z r.c) (j-z r.c)

theorem increasing (z : Site) (j : ℕ) : StrictMono (r.right z j) :=
  fun _ _ => shift_strict _ _ _ _

theorem start (l : z r.c < j) : r.right z j (z r.c) = j := by
  simp [right,shift]; omega

structure Places (z w : Site) (j : ℕ) : Prop where
  keep : ∀ i, i < r.u → w i = z i
  send : ∀ i, w (r.old i) = r.right z j (z i)

theorem place (l : z r.u < j) : ∃ w, r.Places z w j := by
  have e := r.lt
  have f := z.strictMono e
  let g (i : ℕ) := if i < r.u then z i else r.right z j (z (i-(r.u-r.c)))
  have m : StrictMono g := by
    intro a b h
    dsimp [g]; split
    · rename_i ha
      split
      · exact z.strictMono h
      · rename_i hb
        have v := (r.increasing z j).monotone
          (z.monotone (show r.c ≤ b-(r.u-r.c) by omega))
        rw [r.start (f.trans l)] at v
        exact ((z.strictMono ha).trans l).trans_le v
    · split
      · omega
      · exact r.increasing z j (z.strictMono (show a-(r.u-r.c) < b-(r.u-r.c) by omega))
  refine ⟨⟨⟨g,m.injective⟩,m.le_iff_le⟩,fun i hi => if_pos hi,?_⟩
  intro i
  change g (r.old i) = _
  by_cases k : i < r.c
  · simp [g,old,shift,k.trans e,not_le.mpr k,right,not_le.mpr (z.strictMono k)]
  · have u : i+(r.u-r.c) ≥ r.u := by omega
    simp [g,old,shift,le_of_not_gt k,not_lt.mpr u,right]

variable {r}

theorem Places.edge (m : r.Places z w j) (l : z r.c < j) : w r.u = j := by
  rw [← r.at_cut,m.send,r.start l]

theorem Places.before (m : r.Places z w j) (h : FitsAt (a+1) p) (l : a < r.u) :
    tag w p = tag z p := tag_same h (fun i u => m.keep i (u.trans_lt l))

theorem Places.after (m : r.Places z w j) (p : Price) :
    tag w (lift r.c (r.u-r.c) p) = lift (z r.c) (j-z r.c) (tag z p) := by
  apply Price.ext
  change rename w (rename r.old p.word) = rename (r.right z j) (rename z p.word)
  simp only [rename,List.map_map]
  apply List.map_congr_left
  rintro ⟨v,q⟩ _
  cases q with
  | label x => simp only [Function.comp_apply,moveRow,moveSecond,m.send]
  | _ => rfl

end R5KCollapse.Turn
