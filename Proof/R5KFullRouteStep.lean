import R5KLowerRestart

/-! Every old slot keeps its realization as the program grows. -/
set_option autoImplicit false
noncomputable section
namespace R5KFullRoute
open R5KLowerRestart R5KLowerRestart.Route Price
variable {P : Route} {G H : Stage} {z w : ℕ → P.Name} {p q : Price} {i j : ℕ}

abbrev Inc (G : Stage) (z : ℕ → P.Name) := ∀ i j, i < j → j < G.width → z i < z j

theorem cost_lt (m : Inc G z) (a : FitsAt G.width p) (b : FitsAt G.width q)
    (l : p < q) : P.Cheaper (roll z p) (roll z q) := by
  obtain ⟨s,r⟩ := eventually_all (R := fun i t => (z i).born ≤ t) (List.range G.width)
    (fun i _ => ⟨(z i).born,fun _ e => e⟩)
  refine ⟨s,?_⟩
  intro t e
  let f := fun i => P.pos (z i) t
  let g := fun i => if i < G.width then f i else f (G.width-1) + (i+1-G.width)
  have born : ∀ i, i < G.width → (z i).born ≤ t := fun i h => r _ e i (List.mem_range.mpr h)
  have mono : StrictMono g := by
    apply strictMono_nat_of_lt_succ
    intro i
    by_cases h : i+1 < G.width
    · have v : i < G.width := by omega
      simp only [g,if_pos h,if_pos v]
      exact (lt_at (born _ v) (born _ h)).mp (m _ _ (Nat.lt_succ_self _) h)
    by_cases v : i < G.width
    · simp only [g,if_neg h,if_pos v,show G.width-1 = i by omega]; omega
    simp only [g,if_neg v,if_neg h]; omega
  have eq : ∀ i, i < G.width → f i = g i := fun _ h => (if_pos h).symm
  change rename f p.key < rename f q.key
  rw [(Certificate.scope a).eq eq,(Certificate.scope b).eq eq]
  exact strict mono l

structure Model (G : Stage) (z : ℕ → P.Name) : Prop where
  inc : Inc G z
  edge : ∀ {i j p}, G.reg i j p → mark < p → P.Edge (z i) (z j) (roll z p)

theorem lower (fair : P.Fair) (m : Inc G z) (b : j < G.width)
    (f : FitsAt (i+1) p) (h : mark < p) (g : FitsAt (i+1) q) (l : p ≤ q)
    (e : P.Edge (z i) (z j) (roll z q)) (ij : i < j) : P.Edge (z i) (z j) (roll z p) := by
  rcases l.lt_or_eq with l|rfl
  · have a : i+1 ≤ G.width := ij.trans b
    refine e.lower fair (legal_roll z f h (fun _ _ u v => m _ _ u (v.trans_le a)) ?_)
      (cost_lt m (f.mono a) (g.mono a) l)
    intro k hk
    rcases (Nat.le_of_lt_succ hk).lt_or_eq with v|rfl
    · exact (m _ _ v (ij.trans b)).le
    exact le_rfl
  exact e

theorem Model.paid (d : Model G z) (fair : P.Fair) (h : Paid G i j p) :
    P.Edge (z i) (z j) (roll z p) := by
  obtain ⟨f,q,r,l,u⟩ := h
  obtain ⟨ij,b,g⟩ := G.valid r
  exact lower fair d.inc b f u g l (d.edge r (u.trans_le l)) ij

theorem agree (f : FitsAt i p) (e : ∀ a, a < i → z a = w a) : roll z p = roll w p := by
  funext u
  exact (Certificate.scope f).eq fun a l => congrArg u (e a l)

theorem splice (r : Turn G H) (m : Inc G z) (f : P.Name → P.Name)
    (inc : ∀ i j, i < j → j < r.u → f (z i) < f (z j))
    (lo : ∀ i, i < r.u → f (z i) < z r.c)
    (fixed : ∀ i, i < r.c → f (z i) = z i) :
    ∃ w : ℕ → P.Name, Inc H w ∧ (∀ i, w (r.old i) = z i) ∧ (∀ i, i < r.u → w i = f (z i)) := by
  let w := fun i => if i < r.u then f (z i) else z (i-(r.u-r.c))
  have rc := r.lt
  have old (i) : w (r.old i) = z i := by
    by_cases k : i < r.c
    · simp only [w,Turn.old,QB.shift,if_neg k.not_ge,if_pos (k.trans rc),fixed _ k]
    simp only [w,Turn.old,QB.shift,if_pos (not_lt.mp k),if_neg (show ¬ i+(r.u-r.c) < r.u by omega),Nat.add_sub_cancel]
  refine ⟨w,?_,old,fun _ l => if_pos l⟩
  intro i j l b
  have ww := r.width
  by_cases v : j < r.u
  · simp only [w,if_pos v,if_pos (l.trans v)]; exact inc i j l v
  have k : j-(r.u-r.c) < G.width := by omega
  by_cases u : i < r.u
  · simp only [w,if_pos u,if_neg v]
    rcases (show r.c ≤ j-(r.u-r.c) by omega).lt_or_eq with t|t
    · exact (lo i u).trans (m _ _ t k)
    exact (lo i u).trans_eq (congrArg z t)
  simp only [w,if_neg v,if_neg u]
  exact m _ _ (by omega) k
end R5KFullRoute
