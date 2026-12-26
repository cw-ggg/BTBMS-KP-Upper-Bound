import R5TRRankBase

/-! Special copies at their original level, including loss of the entire copied height. -/
set_option autoImplicit false
namespace R5TRRank
open BTBMS BTBMS.Scan BTBMS.Closure

def Correspond (K H : Forest) := corrP_E2 K H ∧ (g K = g H ∨ Short K)

theorem carry {K H : Forest} {b a : ℕ} (h : Correspond K H) (old : Host b a H) : Host b a K := by
  refine ⟨(mono h.1.2.1).trans old.1,?_⟩
  rcases h.2 with eq|s
  · apply retIn_of_entCorr_E2 h.1.2.2.1 _ old.2
    intro _ J' J hr lt
    unfold ret at *
    rw [eq]
    exact lt_of_le_of_lt (mono hr) lt
  · exact short_host s

theorem truncate {H : Forest} {b a : ℕ} (old : Host b a H) : Host b a (.node H.cols.dropLast) := by
  refine ⟨(mono (profile_dropLast_le_E2 H)).trans old.1,?_⟩
  by_cases hc : H.cols.dropLast = []
  · rw [hc]; exact short_host short_empty
  intro c col he y hy hp
  unfold ret g
  rw [profile_dropLast_E2 hc]
  exact old.2 _ _ (colAt_dropLast_E2 he) y hy hp

theorem corr_extend (ys : List Column) (zs : Column) (q : ℕ) (H K : Forest)
    (h : Correspond K H) : Correspond (.node (ys ++ [zs ++ [(q,K)]]))
      (.node (ys ++ [zs ++ [(q,H)]])) := by
  refine ⟨corrP_snoc_E2 _ _ _ _ _ h.1,?_⟩
  rcases ys with _|⟨y,ys⟩
  · rcases zs with _|⟨⟨p,J⟩,zs⟩
    · simp only [List.nil_append]
      rcases h.2 with e|s
      · left; rw [first,first,e]
      · exact Or.inr (short_single s _)
    · left; simp only [List.nil_append,List.cons_append,first]
  · left; exact congrArg depth (profile_first_E2 y _ _)

theorem naked (p N : ℕ) : Short (.node [(p,Tree.empty)::List.replicate N (p,Tree.empty)]) := by
  change spxAll (fun _ col => ∀ y ∈ col, g y.2 < g (.node [(p,Tree.empty)::
    List.replicate N (p,Tree.empty)])) 0 _
  rw [spxAll_node,first,empty]
  rintro (_|j) col hc <;> simp at hc
  subst col
  have hx : ∀ y : ℕ × Forest, y ∈ (p,Tree.empty)::List.replicate N (p,Tree.empty) → y = (p,Tree.empty) := by
    intro y h; exact (List.mem_cons.mp h).elim id List.eq_of_mem_replicate
  exact ⟨fun y hy => by rw [hx y hy]; exact Nat.zero_lt_one,
    fun y hy => by rw [hx y hy]; intro c l he; rw [spx_colAt_empty] at he; contradiction⟩

theorem corr_top (cs : List Column) {P : Column} {p N : ℕ} {F : Forest}
    (hf : F.cols ≠ []) (hn : P = [] → 1 ≤ N) (ho : spxNoninc (P ++ [(p,F)])) :
    Correspond (.node (cs ++ [P ++ List.replicate N (p,Tree.node F.cols.dropLast)]))
      (.node (cs ++ [P ++ [(p,F)]])) := by
  refine ⟨corrP_top_E2 cs hf hn ho,?_⟩
  rcases cs with _|⟨c,cs⟩
  · rcases P with _|⟨⟨q,H⟩,P⟩
    · obtain ⟨k,rfl⟩ : ∃ k, N = k+1 := ⟨N-1,by have := hn rfl; omega⟩
      simp only [List.nil_append,List.replicate_succ]
      by_cases hc : F.cols.dropLast = []
      · rw [hc]; exact Or.inr (naked p k)
      left; rw [first,first,g,profile_dropLast_E2 hc]; rfl
    · left; simp only [List.nil_append,List.cons_append,first]
  · left; exact congrArg depth (profile_first_E2 c _ _)

theorem special {A B : Forest} {b n : ℕ} (hL : InL A) (h : Good b A)
    (hk : stepKind A = some .special) (he : expand A n = some B) : Good b B := by
  obtain ⟨π,G,cs,P,p,F,N,r,hg,hc,hf,hn,rfl⟩ := spx_special_shape hL hk he
  have ha : A.colAt ⟨π,cs.length⟩ = some (P ++ [(p,F)]) := by simp [Tree.colAt,hg,hc]
  have ho := spx_condH_col hL.2.2.1 ha
  refine (spxAll_replace (φ := fun a col => ∀ x ∈ col, Host b a x.2) Correspond
    (fun cs' => corr_top cs' hf hn ho) corr_extend ?_ π A G cs 0 r hg hc h ?_ ?_).1
  · intro a zs q H K hr h' x hx
    rcases List.mem_append.mp hx with hy|hy
    · exact h' x (List.mem_append_left _ hy)
    rw [List.mem_singleton.mp hy]; exact carry hr (h' (q,H) (by simp))
  · intro x hx
    rcases spx_mem_special hx with hy|rfl
    · exact h _ _ ha x (List.mem_append_left _ hy)
    exact truncate (h _ _ ha (p,F) (by simp))
  · intro x hx
    rcases spx_mem_special hx with hy|rfl
    · exact spxAll_height h ha x (List.mem_append_left _ hy)
    exact spxAll_dropLast (spxAll_height h ha (p,F) (by simp))

end R5TRRank
