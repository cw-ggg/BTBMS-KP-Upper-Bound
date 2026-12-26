import R5TRNeighborsReflect
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5TRNeighbors.Native
open BTBMS BTBMS.Scan BTBMS.Closure
variable {E : Forest} {e : EntryAddr} {l r t : ℕ}

abbrev atCol (e : EntryAddr) (i : ℕ) : ColAddr := ⟨e.heightPath,i⟩

theorem resolves (e : EntryAddr) (h : l < r) :
    (atCol e r).resolve 0 ((atCol e l).num 0) = some (atCol e l) :=
  (ColAddr.resolve_spec ..).mpr ⟨.inr ⟨rfl,h⟩,rfl⟩

theorem pathRoot (v : InL E) (u : l < r)
    (first : (parents E (atCol e l))[0]? = some (e.col.num 0))
    (inner : ∀ i, l < i → i < r → ∃ p, (parents E (atCol e i))[0]? = some p ∧ e.col.num 0 < p)
    (low : l ≤ t) (high : t < r) :
    Path E (actualKeys E) (atCol e r) [] ((atCol e t).num 0) ((atCol e l).num 0) := by
  induction t,low using Nat.le_induction with
  | base => exact .refl
  | succ t lower ih =>
    obtain ⟨p,g,above⟩ := inner (t+1) (by omega) high
    have earlier := ih (by omega)
    have route := v.2.2.2.1 _ (mem_colAddrs_of_parents g) _ _ g
    rw [cutQuery_zero,if_pos rfl] at route
    have d : (atCol e (t+1)).num 0 - 1 = (atCol e t).num 0 := by
      simp [atCol,num_heightPath]
    rw [d] at route
    have same := resolves e high
    have lt : (atCol e t).num 0 < (atCol e (t+1)).num 0 := by
      simp [atCol,num_heightPath]
    have reach := (path_congr_stack v.1 (fun _ h => ColAddr.resolve_of_resolve_lt same h) lt).mp route
    refine Relation.ReflTransGen.head ⟨_,same,by rw [Scan.resp_eq_parents,cursor_nil_right]; exact g⟩ ?_
    apply path_functional v.1 reach earlier
    by_contra! bad
    have back := path_functional v.1 earlier reach bad.le
    rcases Relation.ReflTransGen.cases_head back with eq|⟨q,⟨c,s,w⟩,tail⟩
    · exact bad.ne' eq
    rw [resolves e u] at s
    cases s
    rw [Scan.resp_eq_parents,cursor_nil_right,first] at w
    cases w
    exact above.not_ge (path_le v.1 tail)

theorem anyKeys {c : ColAddr} {s t : ℕ} {ks ks' : KeySys} (h : Path E ks c [] s t) :
    Path E ks' c [] s t := by
  induction h with
  | refl => exact .refl
  | tail _ a ih =>
    obtain ⟨o,b,d⟩ := a
    rw [Scan.resp_eq_parents,cursor_nil_right] at d
    exact ih.tail ⟨o,b,by rw [Scan.resp_eq_parents,cursor_nil_right]; exact d⟩

theorem riseAt (v : InL E) (first : (parents E (atCol e l))[0]? = some (e.col.num 0))
    (next : (parents E (atCol e r))[0]? = some (e.col.num 0)) :
    IsUpward E (atCol e r) 0 ((atCol e l).num 0) := by
  have mem := mem_colAddrs_of_parents next
  rw [parents_getElem?,Option.map_eq_some_iff] at next
  obtain ⟨⟨p,H⟩,g,h⟩ := next
  change p = _ at h
  subst p
  obtain ⟨col,b⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp mem)
  rw [Tree.entryAt,b,Option.bind_some] at g
  rw [IsUpward,b]; simp only [g]
  exact parent_lt_num v.1 first

theorem success (std : IsStd E) (u : l < r)
    (first : (parents E (atCol e l))[0]? = some (e.col.num 0))
    (next : (parents E (atCol e r))[0]? = some (e.col.num 0))
    (inner : ∀ i, l < i → i < r → ∃ p, (parents E (atCol e i))[0]? = some p ∧ e.col.num 0 < p) :
    Success (litCap E (atCol e r) 0 ((atCol e l).num 0)) (localSuffix E (atCol e r)) := by
  have v := std_inL std
  have mem := mem_colAddrs_of_parents next
  have rise := riseAt v first next
  apply cap_completion v (std_condP std) (cof_of_KS v (KS_std std)) _ _ _ rise
  · exact condV_litCap_D7 v.1 mem (Nat.zero_le _) (ColAddr.resolve_lt (resolves e u))
  · apply condI_litCap_D7 v.2.1 mem (Nat.zero_le _)
    intro _ π ci ei h
    change e.col.path ++ [(e.col.col,e.idx)] = π ++ [(ci,ei)] at h
    have hp := List.append_inj h (by simpa using congrArg List.length h)
    simp only [List.cons.injEq,Prod.mk.injEq] at hp
    rw [←hp.1,←hp.2.1.1]
    exact (parent_lt_num v.1 first).le
  apply condAK_litCap_D7 v rise
  rw [cutQuery_zero,cutStart,if_pos rfl]
  have eq : (atCol e r).num 0 - 1 = (atCol e (r-1)).num 0 := by
    simp only [atCol,num_heightPath]; omega
  rw [eq]
  exact anyKeys (pathRoot v u first inner (by omega) (by omega))
end R5TRNeighbors.Native
