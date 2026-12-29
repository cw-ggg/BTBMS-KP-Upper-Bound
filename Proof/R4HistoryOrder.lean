import R4HistorySupport

/-! Strict descent. Induction at fixed width only uses a finite label list.
There is no well-order hypothesis on X or on a physical standard domain. -/
set_option autoImplicit false
namespace QB.History
variable {X : Type} {lt : X → X → Prop} {A B : X → Prop}
  {P U V W : Word X} {r d : Row X} {i j c n : Nat} {x : X}

theorem Linear.row_trans (ord : Linear lt) {a b d : Row X}
    (h : rowLT lt a b) (g : rowLT lt b d) : rowLT lt a d := by
  rcases h with ⟨n,e,f⟩ | ⟨e,f⟩ <;> rcases g with ⟨m,k,l⟩ | ⟨k,l⟩
  · exact .inl ⟨m,k,fun i hi => Nat.lt_trans (f i hi) (l n e)⟩
  · exact .inl ⟨n,k.symm.trans e,f⟩
  · exact .inl ⟨m,k,e.symm ▸ l⟩
  · refine .inr ⟨e.trans k, ?_⟩
    generalize a.second = p at *
    generalize b.second = q at *
    generalize d.second = s at *
    cases p <;> cases q <;> cases s <;> simp_all [secondLT]
    · exact ord.trans f l
    · omega

theorem Linear.irrefl (ord : Linear lt) (U : Word X) : ¬ Below lt U U := by
  apply List.lex_irrefl _ U
  rintro ⟨p,q⟩ (⟨n,he,h⟩|⟨_,h⟩)
  · exact Nat.lt_irrefl _ (h n he)
  · cases q <;> simp [secondLT, ord.irr] at h

theorem lex_prefix (P : Word X) (h : Below lt U V) : Below lt (P ++ U) (P ++ V) := by
  induction P with
  | nil => exact h
  | cons a P ih => exact .cons ih

theorem cut_starts (P : Word X) (c : Nat) (r : Row X) (n : Nat) :
    ∃ t, cut P c r n = r :: t := by
  rw [cut,blocks,copyAt_zero]; exact ⟨_,rfl⟩

theorem Step.below (e : Step lt A U V) (h : Valid U) : Below lt V U := by
  cases e with
  | @act P r t a =>
    have hp := (valid_last.mp h).1
    apply lex_prefix
    cases a with
    | erase => exact .nil
    | @first c d q n hd =>
      obtain ⟨_,eq⟩ := cut_starts P c d n
      rw [eq]
      exact .rel (.inl ⟨c,rfl,(donor hp hd).early.1⟩)
    | @second c d p n hd =>
      obtain ⟨_,eq⟩ := cut_starts P c ⟨some p,d.second⟩ n
      rw [eq]
      refine .rel (.inr ⟨rfl,?_⟩)
      have he := (donor hp hd).early.2
      change secondLT lt d.second (.pos c)
      cases e : d.second with
      | pos i => exact he i e
      | _ => trivial
    | @write x q p _ hx =>
      refine .rel (.inr ⟨rfl,?_⟩)
      cases q <;> simp_all [Allows, secondLT, atom]

theorem run_down (ord : Linear lt) (h : Run lt A U V) (hu : Valid U) :
    U = V ∨ Below lt V U := by
  induction h with
  | nil => exact .inl rfl
  | cons e _ ih =>
    right
    rcases ih (e.valid hu) with rfl | g
    · exact e.below hu
    · exact List.lex_trans ord.row_trans g (e.below hu)

abbrev PairLT := Prod.Lex (α:=Nat) (β:=Nat) (· < ·) (· < ·)

def fstCode (p : Option Nat) := (p.map Nat.succ).getD 0

open Classical in
noncomputable def count (lt : X → X → Prop) (L : List X) (x : X) : Nat :=
  (L.filter fun a => decide (lt a x)).length

noncomputable def sndCode (lt : X → X → Prop) (L : List X) : Second X → Nat
  | .label x => count lt L x
  | .star => L.length
  | .pos i => L.length + 1 + i

noncomputable def code (lt : X → X → Prop) (L : List X) (r : Row X) :=
  (fstCode r.first, sndCode lt L r.second)

theorem count_lt (ord : Linear lt) {L : List X} (hx : x ∈ L) : count lt L x < L.length := by
  classical
  exact List.length_filter_lt_length_iff_exists.mpr ⟨x,hx,by simp [ord.irr]⟩

theorem count_strict (ord : Linear lt) {L : List X} {y : X} (h : lt x y) (hx : x ∈ L) :
    count lt L x < count lt L y := by
  classical
  have aux : ∀ K : List X, count lt K x ≤ count lt K y ∧
      (x ∈ K → count lt K x < count lt K y) := by
    intro K
    induction K with
    | nil => simp [count]
    | cons a K ih =>
      by_cases ha : lt a x
      · have hax : x ≠ a := by intro e; subst a; exact ord.irr _ ha
        simpa [count, ha, ord.trans ha h, hax] using ih
      · by_cases hb : lt a y
        · simp only [count, List.filter_cons, decide_eq_true_eq, if_neg ha, if_pos hb,
            List.length_cons] at *
          omega
        · have hax : x ≠ a := by intro e; subst a; contradiction
          simpa [count, ha, hb, hax] using ih
  exact (aux L).2 hx

theorem code_lt (ord : Linear lt) {L : List X} (h : rowLT lt r d)
    (hx : ∀ x, r.second = .label x → x ∈ L) : PairLT (code lt L r) (code lt L d) := by
  unfold code
  rcases h with ⟨k,he,hf⟩ | ⟨he,hg⟩
  · apply Prod.Lex.left
    rw [he]
    cases e : r.first with
    | none => exact Nat.zero_lt_succ _
    | some a => exact Nat.succ_lt_succ (hf a e)
  · rw [he]
    apply Prod.Lex.right
    generalize r.second = q at *
    generalize d.second = t at *
    cases q <;> cases t <;> simp_all [secondLT, sndCode]
    · exact count_strict ord hg hx
    · exact count_lt ord hx
    · have h' := count_lt ord hx; omega
    · omega

theorem lex_code (ord : Linear lt) {L : List X} (h : Below lt U V)
    (hx : ∀ x, Visible U x → x ∈ L) :
    List.Lex (fun a b => PairLT (code lt L a) (code lt L b)) U V := by
  induction h with
  | nil => exact .nil
  | rel hr => exact .rel (code_lt ord hr (fun x e => hx x ⟨_,List.mem_cons_self,e⟩))
  | cons _ ih =>
    exact .cons (ih fun x ⟨a,ha,e⟩ => hx x ⟨a,List.mem_cons_of_mem _ ha,e⟩)

theorem boundedLexInduction (f : Row X → Nat × Nat) (L : Nat) (C : Word X → Prop)
    (step : ∀ W, W.length ≤ L → (∀ T, T.length ≤ L →
      List.Lex (fun a b => PairLT (f a) (f b)) T W → C T) → C W)
    (U : Word X) (hU : U.length ≤ L) : C U := by
  induction L generalizing C U with
  | zero =>
    have hz : U = [] := by simpa using hU
    subst U
    exact step [] (Nat.le_refl _) (fun _ _ h => nomatch h)
  | succ L ih =>
    have base := step [] (Nat.zero_le _) (fun _ _ h => nomatch h)
    have wf : WellFounded PairLT := (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
    have aux : ∀ k a, f a = k → ∀ T : Word X, T.length ≤ L → C (a::T) := by
      intro k
      induction k using wf.induction with
      | h k rec =>
        intro a he
        apply ih (fun T => C (a::T))
        intro T ht sub
        refine step _ (Nat.succ_le_succ ht) ?_
        rintro (_|⟨b,S⟩) hs h
        · exact base
        have hS := Nat.le_of_succ_le_succ hs
        cases h with
        | rel h => exact rec (f b) (he ▸ h) b rfl S hS
        | cons h => exact sub S hS h
    cases U with
    | nil => exact base
    | cons a T => exact aux _ a rfl _ (Nat.le_of_succ_le_succ hU)

#print axioms Step.below
#print axioms boundedLexInduction
end QB.History
