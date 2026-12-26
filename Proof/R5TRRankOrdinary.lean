import R5TRRankBase

/-! Adapt the physical-address arguments of Closure.hostSP_E3 and hostCP_E3
in Plan/U2 to the first depth. A strict loss of terminal multiplicity alone
does not lower the host grade. In the last phase a changed chain is short. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TRRank
open BTBMS BTBMS.Scan BTBMS.Closure

theorem cut_chain : ∀ k H, Chain_E3 k H → Short (replaceAt 0 0 Tree.empty k H)
  | 0, .node cs, h => by
    obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp (show cs.length = 1 from h)
    rw [put_zero_D3 _ (by simp)]
    exact short_empty
  | k+1, _, ⟨p,H,rfl,h⟩ => by
    rw [put_single_E3]; exact short_single (cut_chain k H h) p

theorem continuation {A : Forest} {sd : StopData} {rd : RootData} {n k : ℕ} (hL : InL A)
    (hk : stepKind A = some .ordinary) (hsd : stopData A = some sd) (hrd : rootData A = some rd)
    {e : EntryAddr} {x : ℕ × Forest} (hx : A.entryAt e = some x)
    (hon : e.heightPath <+: sd.col.path) (hkn : k ≤ n) :
    let H := replaceAt sd.r (k * period sd) (zs_E3 A sd rd n k) (sd.depth - e.col.path.length - 1) x.2
    g H = g x.2 ∨ Short H := by
  dsimp only
  rw [replaceAt_eq_shift]
  obtain ⟨_,_,_,_,hR,_,hrc,_⟩ := onR_pack_E3 hsd hx hon
  have hRG := (routeOK_shift_D3 sd.r (k * period sd) _ _).2 hR
  rcases put_profile_E3 (zs_E3 A sd rd n k) _ _ hRG with a|ch
  · left; rw [g,a,profile_shift_E3]; rfl
  rcases hkn.eq_or_lt with rfl|lt
  · right; rw [zs_top_E3]; exact cut_chain _ _ ch
  left
  rcases bottom_dich_E3 hL hk hsd hrd hx hon lt ch with a|⟨qr,_,a⟩
  · exact congrArg depth a
  have old := chain_self_E3 ((chain_map_E3 _ _ _).mp ch)
  have rep : sd.Q = List.replicate sd.Q.length (sd.r, Tree.empty) := List.eq_replicate_iff.mpr ⟨rfl,qr⟩
  have t := spx_profile_tower [] sd.r sd.Q.length
  simp only [spxTower,List.replicate_succ',← rep] at t
  rw [hrc,t,sig_iter_coe_E3] at old
  rw [g,a,g,old,List.length_nil,Nat.zero_add]; rfl

theorem copied {A : Forest} (sd : StopData) {b : ℕ} (hP : Good b A) {e0 : EntryAddr} {x0 : Nat × Forest}
    (hx0 : A.entryAt e0 = some x0) (ψ : Nat) (hψ : ψ = 0 ∨ sd.r ≤ e0.col.num 0) :
    Host b (e0.col.num 0 + ψ * period sd) (shift sd.r (ψ * period sd) x0.2) := by
  rw [host_iff]
  refine ⟨by rw [grade_shift]; exact (atEntry hP hx0).1,?_⟩
  intro ρ J' hρ
  rw [shift, entryAt_map_D3] at hρ
  obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.1 hρ
  simp only [Prod.mk.injEq] at hxe
  obtain ⟨hp, rfl⟩ := hxe
  have hδ : ψ * period sd = 0 ∨ sd.r ≤ e0.col.num 0 := by
    rcases hψ with h | h
    · left; rw [h, Nat.zero_mul]
    · exact Or.inr h
  have hp' : x.1 = e0.col.num 0 := shiftVal_host_E3 hδ hp
  have hx' : x0.2.entryAt ρ = some (e0.col.num 0, x.2) := by rw [hx, ← hp']
  obtain ⟨h1, h2⟩ := under_return_E3 hx0 hx'
  have := returns hP hx0 h1 h2
  rw [← shift, grade_shift, grade_shift]; exact this

theorem filled {A : Forest} {sd : StopData} {rd : RootData} {n : Nat} (hL : InL A) {b : ℕ} (hP : Good b A)
    (hk : stepKind A = some .ordinary) (hsd : stopData A = some sd) (hrd : rootData A = some rd)
    {e0 : EntryAddr} {x0 : Nat × Forest} (hx0 : A.entryAt e0 = some x0)
    (hon : e0.heightPath <+: sd.col.path) {k : Nat} (hkn : k ≤ n)
    (hkk : k = 0 ∨ sd.r ≤ e0.col.num 0) :
    Host b (e0.col.num 0 + k * period sd)
      (replaceAt sd.r (k * period sd) (zs_E3 A sd rd n k) (sd.depth - e0.col.path.length - 1) x0.2) := by
  have hE : E1_E3 A sd rd n k (zs_E3 A sd rd n k) := by
    have := zs_E1_E3 (n := n) hL hsd hrd (n - k) (by omega)
    rwa [show n - (n - k) = k by omega] at this
  have hd := period_pos_E3 hsd hrd
  obtain ⟨hl, hhp, hxH, hnum, hR, hN, hrc, hrp, hhc, hat⟩ := onR_pack_E3 hsd hx0 hon
  obtain ⟨hrpA, hhcA⟩ := stop_rpath_E3 hsd
  have hδ : k * period sd = 0 ∨ sd.r ≤ e0.col.num 0 := by
    rcases hkk with h | h
    · left; rw [h, Nat.zero_mul]
    · exact Or.inr h
  refine ⟨(mono (cot_E3 hL hk hsd hrd hx0 hon hkn)).trans (atEntry hP hx0).1,?_⟩
  rcases continuation hL hk hsd hrd hx0 hon hkn with heq|short
  case inr => exact short_host short
  apply ((host_iff b _ _).mpr ⟨(mono (cot_E3 hL hk hsd hrd hx0 hon hkn)).trans
      (atEntry hP hx0).1,?_⟩).2
  intro ρ J' hρ
  rw [heq]
  rw [replaceAt_eq_shift] at hρ
  have hRG := (routeOK_shift_D3 sd.r (k * period sd) _ _).2 hR
  have hPu := put_entryAt_E3 (zs_E3 A sd rd n k) _ _ hRG ρ
  have hbound : ∀ e x, A.entryAt e = some x → IsOwnerReturn A e0 e → profile J' ≤ profile x.2 →
      g J' < g x0.2 := fun _ _ hx hr hl' => lt_of_le_of_lt (mono hl') (returns hP hx0 hx hr)
  by_cases hh : InHole_E3 (sd.depth - e0.col.path.length - 1) (shift sd.r (k * period sd) x0.2) ρ.col
  · obtain ⟨h1, h2⟩ := hPu.1 hh
    rw [h1] at hρ
    obtain ⟨e, ψ, hψ1, hψ2, hψq, ⟨htr, htn, htl⟩, x, hxA, hx1, hc', hx2⟩ := hE _ _ hρ
    have hkn' : k < n := by
      by_contra hc
      rw [show k = n by omega, zs_top_E3, Tree.empty, empty_entryAt_E3] at hρ
      cases hρ
    simp only at hx1
    have hcase : x.1 = e0.col.num 0 ∧ ((k = 0 ∧ e0.col.num 0 < sd.r) ∨ (ψ = k ∧ InQ_E3 sd e)) := by
      unfold shiftVal at hx1
      split_ifs at hx1 with hxr
      · by_cases hψk : ψ = k
        · subst hψk; exact ⟨by omega, Or.inr ⟨rfl, hψq rfl⟩⟩
        · exfalso
          have : (k + 1) * period sd ≤ ψ * period sd := Nat.mul_le_mul_right _ (by omega)
          have : sd.t = sd.r + period sd := by simp only [period]; omega
          rw [Nat.succ_mul] at *
          omega
      · have hk0 : k = 0 := by
          rcases hkk with h | h
          · exact h
          · exfalso; omega
        subst hk0
        exact ⟨by omega, Or.inl ⟨rfl, by omega⟩⟩
    obtain ⟨hxa, hcase⟩ := hcase
    have hcon : e0.Contains e.col := by
      rcases hcase with ⟨-, hlow⟩ | ⟨-, hq⟩
      · exact (low_route_E3 hL.1 hsd hrd hx0 hon hlow).trans htr
      · rcases hq with ⟨h1, -⟩ | ⟨i, -, hi⟩
        · show e0.heightPath <+: e.col.path; rw [h1]; exact hon
        · exact hon.trans ((List.prefix_append _ _).trans hi)
    have hret : IsOwnerReturn A e0 e := by
      have : A.entryAt ⟨e.col, e.idx⟩ = some (e0.col.num 0, x.2) := by rw [← hxa]; exact hxA
      exact isOwnerReturn_of_parent hcon this
    have hle : profile J' ≤ profile x.2 := by
      rcases hx2 with ⟨-, hJ'⟩ | ⟨hon', hJ'⟩
      · simp only at hJ'; rw [hJ', profile_shift_E3]
      · simp only at hJ'; rw [hJ']; exact cot_E3 hL hk hsd hrd hxA hon' hψ2
    exact hbound e x hxA hret hle
  · by_cases hr : IsRoute_E3 (sd.depth - e0.col.path.length - 1) (shift sd.r (k * period sd) x0.2) ρ
    · rw [hPu.2.1 hh hr] at hρ
      obtain ⟨y, hy, hye⟩ := Option.map_eq_some_iff.1 hρ
      simp only [Prod.mk.injEq] at hye
      obtain ⟨hp, hJ'⟩ := hye
      rw [shift, entryAt_map_D3] at hy
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hy
      have hxa : x.1 = e0.col.num 0 := shiftVal_host_E3 hδ hp
      have hx' : x0.2.entryAt ρ = some (e0.col.num 0, x.2) := by rw [hx, ← hxa]
      obtain ⟨h1, h2⟩ := under_return_E3 hx0 hx'
      have hon' : (under_E3 e0 ρ).heightPath <+: sd.col.path := by
        have := (isRoute_abs_E3 hrp ρ).2 ((isRoute_map_E3 _ _ _ _).1 hr)
        rwa [IsRoute_E3, hrpA] at this
      have hlen : (under_E3 e0 ρ).col.path.length = e0.col.path.length + 1 + ρ.col.path.length := by
        simp [under_E3, EntryAddr.heightPath]; omega
      refine hbound _ _ h1 h2 ?_
      rw [← hJ']
      have := cot_E3 (n := n) hL hk hsd hrd h1 hon' hkn
      rw [replaceAt_eq_shift, hlen] at this
      convert this using 3 <;> first | omega | rfl
    · rw [hPu.2.2 hh hr, shift, entryAt_map_D3] at hρ
      obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.1 hρ
      simp only [Prod.mk.injEq] at hxe
      obtain ⟨hp, hJ'⟩ := hxe
      have hxa : x.1 = e0.col.num 0 := shiftVal_host_E3 hδ hp
      have hx' : x0.2.entryAt ρ = some (e0.col.num 0, x.2) := by rw [hx, ← hxa]
      obtain ⟨h1, h2⟩ := under_return_E3 hx0 hx'
      refine hbound _ _ h1 h2 ?_
      rw [← hJ', ← shift, profile_shift_E3]

theorem ordinary {A B : Forest} {b n : ℕ} (hL : InL A) (h : Good b A)
    (hk : stepKind A = some .ordinary) (he : expand A n = some B) : Good b B := by
  obtain ⟨sd,rd,hs,hr,_⟩ := ord_output_D3 hL hk he
  apply byEntry
  intro e y hy
  rcases ord_entry_origin_E3 hL hk he hs hr hy with ⟨_,_,a⟩|⟨hon,x,hx,rfl⟩|
    ⟨_,u,k,hkn,⟨_,ht,_⟩,x,hx,_,hc,orig⟩
  · exact atEntry h a
  · have q := filled (n := n) hL h hk hs hr hx hon (Nat.zero_le n) (Or.inl rfl)
    rw [Nat.zero_mul,Nat.add_zero,replaceAt_zero_E3] at q
    exact q
  · rw [hc]
    rcases orig with ⟨_,e'⟩|⟨onRoute,e'⟩
    · rw [e']; exact copied sd h hx k (Or.inr ht)
    · rw [e']; exact filled hL h hk hs hr hx onRoute hkn (Or.inr ht)

end R5TRRank
