import R5KPriceRanksAxis
set_option autoImplicit false
noncomputable section
namespace R5KPriceRanks.Axis
open R5KLowerRestart.Inner R5KLowerPrice.Bridge BTBMS
variable {X : Type} [LinearOrder X] {k n c a b : ℕ} {A : Axis X}
  {f : ℕ → X} {D V : Word} {P R Q : Row}

structure Reads (A : Axis X) (k : ℕ) (D : Word) (f : ℕ → X) : Prop where
  good : A.Good D.length f
  edge : ∀ i T, D[i]? = some T → ∀ e ∈ T, A.Edge k e.2 (f e.1) (f i)

theorem Reads.left (r : A.Reads k (D ++ V) f) : A.Reads k D f := by
  have l : D.length ≤ (D ++ V).length := by simp
  refine ⟨⟨fun i h => r.good.1 _ (h.trans_le l),fun _ _ h t => r.good.2 h (t.trans_le l)⟩,?_⟩
  intro i T e
  exact r.edge i T (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).choose,e])

theorem Reads.last (r : A.Reads k (D ++ [R]) f) : ∀ e ∈ R, A.Edge k e.2 (f e.1) (f D.length) :=
  r.edge D.length R (by simp)

theorem Reads.start (A : Axis X) (k) : ∃ f, A.Reads k [[],[(0,k+5)]] f := by
  refine ⟨fun j => if j=0 then A.W.p else A.W.E,⟨?_,?_⟩,?_⟩
  · intro j _; dsimp only; split; exact A.low; exact A.low.trans A.W.lt
  · intro i j ij jn; simp at jn
    simp [show i = 0 by omega,show j ≠ 0 by omega,A.W.lt]
  rintro (_|_|i) T e <;> simp at e
  · subst T; simp
  subst T
  intro t m; obtain rfl := List.mem_singleton.mp m
  exact ⟨by simp,A.W.start (by decide) ((OmegaY.PTO.axis_fits ..).mpr ((A.high _ _).trans A.low).le)⟩

set_option maxHeartbeats 700000 in
theorem repeatBlock (shape : RowsAt 0 D) (row : RowAt D.length Q)
    (r : A.Reads k D f) (hc : c < D.length) (u : X) (last : ∀ i, i < D.length → f i < u)
    (ctrl : A.Edge k a (f c) u) (term : ∀ e ∈ Q, e.2 < a ∧ A.Edge k e.2 (f e.1) u)
    (valid : ∀ n, RowsAt 0 (D ++ blocks D c Q n)) (n : ℕ) : ∃ h, A.Reads k (D ++ blocks D c Q n) h ∧
      ∀ i, i < D.length → h (QB.shift c (n*(D.length-c)) i) = f i := by
  induction n with
  | zero => exact ⟨f,by simpa [blocks],by simp [QB.shift]⟩
  | succ n ih =>
    obtain ⟨w,rw',old⟩ := ih
    let U := D ++ blocks D c Q n
    let d := n*(D.length-c)
    let t := (n+1)*(D.length-c)
    have td : t = d + (D.length-c) := Nat.succ_mul ..
    have len : U.length = D.length + d := by simp [U,block_len hc,d]
    have mid : c + d < U.length := by omega
    have sh (i) (hi : i < D.length) : QB.shift c d i < U.length := by unfold QB.shift; split <;> omega
    have root : w (c+d) = f c := by simpa [QB.shift,d] using old c hc
    have bounds (i) (hi : i < U.length) : w i < u := by
      have y : w (D.length-1+d) = f (D.length-1) := by
        simpa [QB.shift,show c ≤ D.length-1 by omega,d] using old (D.length-1) (by omega)
      rcases (show i ≤ D.length-1+d by omega).lt_or_eq with v|v
      · exact ((rw'.good.2 v (show D.length-1+d < U.length by omega)).trans_eq y).trans
          (last _ (by omega))
      exact (congrArg w v).trans_lt (y.trans_lt (last _ (by omega)))
    obtain ⟨g,hg,lo,fix,keep,send⟩ := A.reflect rw'.good mid bounds (root.symm ▸ ctrl : A.Edge k a (w (c+d)) u)
    rw [root] at lo send
    let h (i) := if i < U.length then g i else f (i-t)
    have agree (i) (hi : i < U.length) : h i = g i := if_pos hi
    have fresh (i) (hi : c ≤ i) : h (i+t) = f i := by
      simp [h,show ¬ i+t < U.length by omega]
    have next (i) (hi : i < D.length) : h (QB.shift c t i) = f i := by
      by_cases l : c ≤ i
      · rw [QB.shift,if_pos l]; exact fresh _ l
      rw [QB.shift,if_neg l,agree i (by omega),fix _ (by omega)]
      simpa [QB.shift,l] using old i hi
    have top : (D ++ blocks D c Q (n+1)).length = D.length+t := by rw [List.length_append,block_len hc]
    refine ⟨h,⟨?_,?_⟩,next⟩
    · rw [top]
      constructor
      · intro i hi
        unfold h; split
        · exact hg.1 _ (by assumption)
        exact r.good.1 _ (by omega)
      intro i j l b
      unfold h; split_ifs with m p q
      · exact hg.2 l p
      · rcases (show c ≤ j-t by omega).lt_or_eq with k|k
        · exact (lo _ m).trans (r.good.2 k (by omega))
        rw [← k]; exact lo _ m
      · omega
      exact r.good.2 (by omega) (by omega)
    rw [blocks_next,← List.append_assoc]
    intro i T e x hx
    by_cases bi : i < U.length
    · rw [List.getElem?_append_left bi] at e
      have sm := (valid n i T e).low x hx
      rw [Nat.zero_add] at sm
      rw [agree _ (sm.trans bi),agree _ bi]
      exact keep _ _ _ (sm.trans bi) bi (rw'.edge _ _ e _ hx)
    rw [List.getElem?_append_right (not_lt.mp bi)] at e
    cases v : i-U.length with
    | zero =>
      rw [v,List.getElem?_cons_zero,Option.some.injEq] at e
      subst T
      rw [show i=c+t by omega,fresh _ le_rfl]
      rcases List.mem_append.mp hx with hx|hx
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        have sy := row.low _ hy
        have q := term _ hy
        change A.Edge k y.2 (h (QB.shift c d y.1)) (f c)
        rw [agree _ (sh _ sy)]
        exact send _ _ (sh _ sy) q.1 (by rw [show w (QB.shift c d y.1) = _ from old _ sy]; exact q.2)
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      have sy := (tail_info (Q:=Q) shape hc).2 y hy
      change A.Edge k y.2 (h (QB.shift c t y.1)) (f c)
      rw [next _ (sy.trans hc)]
      have mem : y ∈ D.getD c [] := by
        unfold suffix at hy; split at hy
        · contradiction
        exact (scan_tail _ _).subset hy
      exact r.edge c _ (by rw [List.getD_eq_getElem _ _ hc,List.getElem?_eq_getElem hc]) _ mem
    | succ j =>
      rw [v,List.getElem?_cons_succ,List.getElem?_map,List.getElem?_drop] at e
      obtain ⟨R',he,rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      have sm := (shape _ _ he).low _ hy
      have bn := (List.getElem?_eq_some_iff.mp he).choose
      change A.Edge k y.2 (h (QB.shift c t y.1)) (h i)
      rw [show i=c+1+j+t by omega,fresh _ (by omega),next _ (by omega)]
      exact r.edge _ _ he _ hy
end R5KPriceRanks.Axis
