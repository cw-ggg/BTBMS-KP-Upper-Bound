import R5TRRankPath

/-! Full profiles have origins along the entire history, before forgetting multiplicity. -/
set_option autoImplicit false
namespace R5TRRank
open BTBMS BTBMS.Scan BTBMS.Closure

theorem strict_inside {A : Forest} (h : IsStd A) {e : EntryAddr} {x : ℕ × Forest}
    (he : A.entryAt e = some x) {ρ : EntryAddr} {J : Forest}
    (hj : x.2.entryAt ρ = some (e.col.num 0,J)) : g J < g x.2 := by
  obtain ⟨hv,hr⟩ := under_return_E3 he hj
  exact std_return h he hv hr

theorem special_corr {A B : Forest} {n : ℕ} (hL : InL A)
    (hk : stepKind A = some .special) (he : expand A n = some B) : corrP_E2 B A := by
  obtain ⟨π,G,cs,P,p,F,N,r,hg,hc,hf,hn,rfl⟩ := spx_special_shape hL hk he
  have ha : A.colAt ⟨π,cs.length⟩ = some (P ++ [(p,F)]) := by simp [Tree.colAt,hg,hc]
  have ho := spx_condH_col hL.2.2.1 ha
  exact (spxAll_replace (φ := fun _ _ => True) corrP_E2 (fun c => corrP_top_E2 c hf hn ho)
    corrP_snoc_E2 (by intros; trivial) π A G cs 0 r hg hc (fun _ _ _ => trivial)
    trivial (by intro _ _ _ _ _; trivial)).2

def Source (A : Forest) (J : Forest) :=
  ∃ e x, A.entryAt e = some x ∧ profile J ≤ profile x.2

theorem source {A B : Forest} {n : ℕ} (hL : InL A) (he : expand A n = some B)
    {e : EntryAddr} {y : ℕ × Forest} (hy : B.entryAt e = some y) : Source A y.2 := by
  by_cases z : A = Tree.empty
  · subst z; rw [expand_empty] at he; cases he; exact ⟨_,_,hy,le_rfl⟩
  obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp (stepKind_isSome z hL.1 hL.2.1)
  cases k with
  | deletion =>
    rw [expand_deletion hk,Option.some.injEq] at he
    subst B
    obtain ⟨c,hc,hi⟩ := Tree.colAt_of_entryAt hy
    exact ⟨e,y,by rw [Tree.entryAt,colAt_dropLast_E2 hc]; exact hi,le_rfl⟩
  | special =>
    obtain ⟨c,hc,hi⟩ := Tree.colAt_of_entryAt hy
    obtain ⟨a,col,ha,_,x,hx,_,rel⟩ :=
      (special_corr hL hk he).2.2.1 e.col c hc y (List.mem_of_getElem? hi)
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hx
    exact ⟨⟨a,i⟩,x,by rw [Tree.entryAt,ha]; exact hi,rel⟩
  | ordinary =>
    obtain ⟨sd,rd,hs,hr,_⟩ := ord_output_D3 hL hk he
    rcases ord_entry_origin_E3 hL hk he hs hr hy with ⟨_,_,a⟩|⟨hon,x,hx,rfl⟩|
      ⟨_,u,k,hkn,_,x,hx,_,_,orig⟩
    · exact ⟨_,_,a,le_rfl⟩
    · have q := cot_E3 (n := n) hL hk hs hr hx hon (Nat.zero_le n)
      rw [Nat.zero_mul,replaceAt_zero_E3] at q
      exact ⟨_,_,hx,q⟩
    · refine ⟨u,x,hx,?_⟩
      rcases orig with ⟨_,e'⟩|⟨onRoute,e'⟩
      · rw [e',profile_shift_E3]
      · rw [e']; exact cot_E3 hL hk hs hr hx onRoute hkn

theorem profile_path (ns : List ℕ) {A B : Forest} (hL : InL A)
    (hv : ns.foldlM paperOp A = some B) {e : EntryAddr} {y : ℕ × Forest}
    (hy : B.entryAt e = some y) : Source A y.2 := by
  induction ns generalizing A with
  | nil => change some A = some B at hv; cases hv; exact ⟨_,_,hy,le_rfl⟩
  | cons n ns ih =>
    rw [List.foldlM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at hv
    obtain ⟨C,hc,hv⟩ := hv
    have ne : A ≠ Tree.empty := by rintro rfl; change none = some C at hc; contradiction
    rw [← expand_eq_paperOp ne hL.1 hL.2.1] at hc
    obtain ⟨_,_,hx,le⟩ := ih (inL_expand hL hc) hv
    obtain ⟨_,_,ha,le'⟩ := source hL hc hx
    exact ⟨_,_,ha,le.trans le'⟩

theorem profile_ceiling (m : ℕ) (ns : List ℕ) {B : Forest}
    (hv : ns.foldlM paperOp (seed m) = some B) {e : EntryAddr} {y : ℕ × Forest}
    (hy : B.entryAt e = some y) : profile y.2 ≤ profile (spxSeedH 0 (m-1)) := by
  obtain ⟨u,⟨q,H⟩,hu,le⟩ := profile_path ns (seed_inL m) hv hy
  cases m with
  | zero => rw [spx_seed_zero_entryAt] at hu; contradiction
  | succ m =>
    obtain ⟨l,_,_,_,_,rfl⟩ := spx_seed_entryAt m u q H hu
    refine le.trans ?_
    change profile (spxSeedH l (m-l)) ≤ profile (spxSeedH 0 m)
    by_cases z : m-l = 0
    · rw [spxSeedH,if_pos z]; exact bot_le
    rw [spxSeedH,if_neg z,spxSeedH,if_neg (by omega),spx_profile_branch,spx_profile_branch,
      WithBot.coe_le_coe,Prod.Lex.le_iff]
    simp only [ofLex_toLex]; omega

end R5TRRank
