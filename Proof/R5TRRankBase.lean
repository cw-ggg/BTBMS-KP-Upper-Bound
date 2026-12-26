import BTBMS.Plan.U2

/-! First-depth grade, full profile comparison, and the strict return invariant. -/
set_option autoImplicit false
namespace R5TRRank
open BTBMS BTBMS.Scan BTBMS.Closure

def depth : WithBot (ℕ ×ₗ ℕ) → ℕ
  | ⊥ => 0
  | (x : ℕ ×ₗ ℕ) => (ofLex x).1 + 1

def g (H : Forest) := depth (profile H)

theorem mono {J H : Forest} (h : profile J ≤ profile H) : g J ≤ g H := by
  unfold g
  generalize profile J = x, profile H = y at *
  cases x with
  | bot => exact Nat.zero_le _
  | coe x =>
    cases y with
    | bot => simp at h
    | coe y =>
      rw [WithBot.coe_le_coe,Prod.Lex.le_iff] at h
      simp only [depth]
      omega

theorem empty : g Tree.empty = 0 := rfl

theorem first (p : ℕ) (H : Forest) (r : Column) (cs : List Column) :
    g (.node (((p,H)::r)::cs)) = g H + 1 := by
  obtain ⟨_|⟨c,t⟩⟩ := H
  · simp [g,profile,profileBody,profileAux,depth]
  · unfold g
    rw [spx_profile_node (by simp),spx_profile_node (by simp),
      spx_profileAux_cons 0 p (by simp [Tree.cols]),spx_profileAux_one]
    rfl

theorem grade_shift (r d : ℕ) (H : Forest) : g (shift r d H) = g H := by
  rw [g,profile_shift_E3]; rfl

theorem grade_seed (l s : ℕ) : g (spxSeedH l s) = s := by
  cases s with
  | zero => rfl
  | succ s => simp only [spxSeedH,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,g,spx_profile_branch]; rfl

def ret (_ : ℕ) (J : Forest) (_ : ℕ) (H : Forest) := g J < g H

def Host (b a : ℕ) (H : Forest) := g H ≤ b ∧ retIn_E2 ret a H

def Good (b : ℕ) (A : Forest) := spxAll (fun a col => ∀ x ∈ col, Host b a x.2) 0 A

theorem atEntry {b : ℕ} {A : Forest} (h : Good b A) {e : EntryAddr} {x : ℕ × Forest}
    (he : A.entryAt e = some x) : Host b (e.col.num 0) x.2 := by
  obtain ⟨col,hc,hi⟩ := Tree.colAt_of_entryAt he
  exact h _ _ hc _ (List.mem_of_getElem? hi)

theorem byEntry {b : ℕ} {A : Forest}
    (h : ∀ (e : EntryAddr) x, A.entryAt e = some x → Host b (e.col.num 0) x.2) : Good b A := by
  intro c col hc x hx
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hx
  exact h ⟨c,i⟩ x (by rw [Tree.entryAt,hc]; exact hi)

theorem returns {b : ℕ} {A : Forest} (h : Good b A) {e0 e : EntryAddr} {x0 x : ℕ × Forest}
    (h0 : A.entryAt e0 = some x0) (he : A.entryAt e = some x) (hr : IsOwnerReturn A e0 e) :
    g x.2 < g x0.2 := by
  have hh : spxAll (retAll_E2 ret) 0 A := fun c col hc y hy => (h _ _ hc y hy).2
  have v := (spx_ret_iff_E2 ret A).mpr hh e0 ((Tree.mem_entryAddrs_iff _ _).mpr (by rw [h0]; rfl))
    e ((Tree.mem_entryAddrs_iff _ _).mpr (by rw [he]; rfl)) hr
  simpa [Tree.heightAt,h0,he,ret] using v

theorem host_iff (b a : ℕ) (H : Forest) : Host b a H ↔ g H ≤ b ∧
    ∀ (ρ : EntryAddr) J, H.entryAt ρ = some (a,J) → g J < g H := by
  apply and_congr_right'
  constructor
  · intro h ρ J e
    obtain ⟨col,hc,hi⟩ := Tree.colAt_of_entryAt e
    exact h _ _ hc _ (List.mem_of_getElem? hi) rfl
  · intro h c col hc y hy hp
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hy
    exact h ⟨c,i⟩ y.2 (by rw [Tree.entryAt,hc,←hp]; exact hi)

theorem seed_good (m : ℕ) : Good (m-1) (seed m) := by
  apply byEntry
  rintro e ⟨p,H⟩ he
  cases m with
  | zero => rw [spx_seed_zero_entryAt] at he; contradiction
  | succ m =>
    obtain ⟨l,hl,_,hn,_,rfl⟩ := spx_seed_entryAt m e p H he
    rw [host_iff]
    refine ⟨by simp [grade_seed],?_⟩
    intro ρ J hj
    obtain ⟨hv,_⟩ := under_return_E3 he hj
    obtain ⟨k,hk,_,_,hq,hJ⟩ := spx_seed_entryAt m _ _ _ hv
    simp only [hJ,grade_seed]
    omega

def Short (H : Forest) := allEnt_E2 (fun J => g J < g H) H

theorem short_empty : Short Tree.empty := by
  intro c col hc; rw [spx_colAt_empty] at hc; contradiction

theorem short_single {H : Forest} (h : Short H) (p : ℕ) : Short (.node [[(p,H)]]) := by
  unfold Short
  rw [first]
  exact allEnt_single_E2 (Nat.lt_succ_self _) fun c col hc y hy =>
    Nat.lt_succ_of_lt (h c col hc y hy)

theorem short_host {H : Forest} {a : ℕ} (h : Short H) : retIn_E2 ret a H :=
  retIn_of_allEnt_E2 fun c col hc y hy _ => h c col hc y hy

end R5TRRank
