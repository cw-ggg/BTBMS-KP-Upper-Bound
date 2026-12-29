import R5BhoPtoFair

/-! 原矩阵的 7、6 两槽改读成数变元和后继图。先移开所有原变元，
空出的 0、1 放两参数，2 用于读取两份集合码。 -/
set_option autoImplicit false
namespace R5BhoPto
open OneY.PairPTO.ACA Second Formula Raw OmegaY.PTO.Sentence Function
variable {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

noncomputable def matrix : Fml → Formula
  | .eq x y => .eq (x+3) (y+3)
  | .pred x => .eq (x+3) (x+3)
  | .rel i x y => if i < 2 then .ex 2 (.and (.rel fstIndex 2 (x+3))
      (.and (.rel sndIndex 2 (y+3)) (.mem 2 i)))
    else if i = 7 then .eq 0 (y+3)
    else if i = 6 then .rel succIndex 1 (y+3)
    else .rel (symbols 0 1 0 0 i) (x+3) (y+3)
  | .neg p => .neg (matrix p)
  | .and p q => .and (matrix p) (matrix q)
  | .ex x p => .ex (x+3) (matrix p)

noncomputable def allBands := Formula.all 0 (.all 1 (.exSet 0 (.exSet 1 (.and (matrix body) wellFounded))))

def lang (W : ℕ → N → N → Prop) (k r : N) (L E : N → Prop) (i : ℕ) :=
  if i = 6 then fun _ y => W succIndex r y else R5KZero.languageAt W k L E i

def Has (W : ℕ → N → N → Prop) (D : (N → Prop) → Prop) (k r : N) :=
  ∃ L, D L ∧ ∃ E, D E ∧ body.Real (lang W k r L E) (fun _ => False) (fun _ => k) ∧
    Induct D (decode W L)

def data (R : Raw W) (k r : N) (L E : N → Prop) : Data (lang W k r L E) where
  G := ⟨R.pair,R.left,R.right,R.left_pair,R.right_pair,R.pair_unpair,
    (R5KZero.dataAt R k L E).G.L,(R5KZero.dataAt R k L E).G.R⟩
  lookup := R.lookup
  get := (R5KZero.dataAt R k L E).get
  layers := R.S r
  arity := k
  z := R.zero
  S := R.S
  r_eq := funext fun _ => funext fun y => propext ((R.succ_graph r y).trans eq_comm)
  k_eq := rfl
  z_eq := (R5KZero.dataAt R k L E).z_eq
  s_eq := (R5KZero.dataAt R k L E).s_eq

theorem read_matrix (p : Fml) (h : p.Pure) (ρ : ℕ → N) (η : ℕ → N → Prop) :
    (matrix p).Real W D ρ η ↔ p.Real (lang W (ρ 0) (ρ 1) (η 0) (η 1))
      (fun _ => False) (fun i => ρ (i+3)) := by
  induction p generalizing ρ with
  | eq => rfl
  | pred => contradiction
  | rel i x y =>
    rw [matrix]
    by_cases e : i < 2
    · rw [if_pos e]
      simp (disch:=omega) only [Real,update_self,update_of_ne]
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl
    rw [if_neg e]
    by_cases b : i = 7
    · subst i;rfl
    by_cases a : i = 6
    · subst i;rfl
    simp only [if_neg b,if_neg a,Real,Fml.Real,lang,R5KZero.languageAt,language,
      if_neg (show i ≠ 0 by omega),if_neg (show i ≠ 1 by omega)]
  | neg _ ih => exact not_congr (ih h _)
  | and _ _ ih jh => exact and_congr (ih h.1 _) (jh h.2 _)
  | ex x p ih =>
    rw [matrix,Real,Fml.Real]
    refine exists_congr fun z => ?_
    have eq : (fun i => update ρ (x+3) z (i+3)) = update (fun i => ρ (i+3)) x z := by
      funext i
      simp [update_apply]
    rw [ih h,eq,update_of_ne (show 0 ≠ x+3 by omega),update_of_ne (show 1 ≠ x+3 by omega)]

theorem read_all (R : Raw W) (ρ : ℕ → N) (η : ℕ → N → Prop) :
    allBands.Real W D ρ η ↔ ∀ k r, Has W D k r := by
  simp only [allBands,real_all,Real,read_matrix body pure,real_wellFounded,
    update_self,update_of_ne (show (0 : ℕ) ≠ 1 by decide)]
  refine forall_congr' fun k => forall_congr' fun r => exists_congr fun L =>
    and_congr Iff.rfl (exists_congr fun E => and_congr Iff.rfl (and_congr ?_ Iff.rfl))
  rw [(data R k r L E).real_body,(data R k r L E).real_body]

theorem lang_num (R : Raw W) (k r : ℕ) (L E : N → Prop) :
    lang W (num R k) (num R r) L E = language W k (r+1) L E := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 8 | 9 | _+10 => rfl
  | 6 =>
    change (fun _ y => W succIndex (num R r) y) = W (runIndex (.const (r+1)))
    rw [graph_const R]
    exact funext fun _ => funext fun y => propext ((R.succ_graph _ y).trans eq_comm)
  | 7 => exact (graph_const R k).symm

theorem original (R : Raw W) (k r : ℕ) (η : ℕ → N → Prop) :
    Has W D (num R k) (num R r) ↔ (scheme k r).Real W D (fun _ => num R k) η := by
  simp only [Has,lang_num,scheme,OmegaY.PTO.Sentence.real_reflection (fun _ => False)]

theorem one (R : Raw W) (k : N) : Has W D k R.zero ↔ R5KZero.Single W D k := by
  have e (L E : N → Prop) : lang W k R.zero L E = R5KZero.languageAt W k L E := by
    funext i
    by_cases a : i = 6
    · subst i
      change (fun _ y => W succIndex R.zero y) = W (runIndex (.const 1))
      rw [graph_const R]
      exact funext fun _ => funext fun y => propext ((R.succ_graph _ y).trans eq_comm)
    exact if_neg a
  simp only [Has,e,R5KZero.Single]

theorem support (p : Fml) (s : Bool) (i : ℕ) (scope : List ℕ) (ok : safe scope p = true)
    (fr : (matrix p).free s i) : i < 2 ∨ (s = false ∧ ∃ j ∈ scope, i = j+3) := by
  induction p generalizing scope with
  | eq x y =>
    simp [safe] at ok
    rcases (show s = false ∧ (i = x+3 ∨ i = y+3) from fr) with ⟨e,h|h⟩
    · exact .inr ⟨e,x,ok.1,h⟩
    exact .inr ⟨e,y,ok.2,h⟩
  | rel j x y =>
    simp [safe] at ok
    have a := ok.1.2
    have b := ok.2
    rw [matrix] at fr
    split_ifs at fr <;> cases s <;> simp [free] at fr ⊢ <;> aesop
  | pred => contradiction
  | neg _ ih => exact ih scope ok fr
  | and _ _ ih jh =>
    rw [safe,Bool.and_eq_true] at ok
    exact Or.elim fr (ih scope ok.1) (jh scope ok.2)
  | ex x _ ih =>
    rcases ih (x::scope) ok fr.2 with h|⟨e,j,h,t⟩
    · exact .inl h
    refine .inr ⟨e,j,?_,t⟩
    exact (List.mem_cons.mp h).resolve_left fun u => fr.1 e (by rw [t,u])

theorem closed (s : Bool) (i : ℕ) : ¬ allBands.free s i := by
  intro h
  rcases (show (s = false → i ≠ 0) ∧ (s = false → i ≠ 1) ∧ (s = true → i ≠ 0) ∧
    (s = true → i ≠ 1) ∧ ((matrix body).free s i ∨ wellFounded.free s i) from h)
    with ⟨a,b,c,d,e|e⟩
  · have f := support body s i [] safe_body e
    cases s <;> simp at a b c d f <;> omega
  cases s <;> simp [wellFounded,allSet,all,imp,coded,free] at a b c d e <;> omega
end R5BhoPto
