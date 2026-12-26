import R5UpperCheckerLogic

/-! 同时改名。每个量词可另取新名字，用原 free 测试避免捕获。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5UpperChecker
open OneY.PairPTO.ACA.Second Formula Function
noncomputable section
open scoped Classical

abbrev MapN := List (ℕ × ℕ)
def sub (l : MapN) (i : ℕ) := (l.lookup i).getD i

theorem pr_sub : Primrec₂ sub :=
  .mk (Primrec.option_getD.comp (Primrec.listLookup.comp Primrec.snd Primrec.fst) Primrec.snd)

@[simp] theorem sub_cons (l : MapN) (x y : ℕ) : sub ((x,y)::l) = update (sub l) x y := by
  funext i
  by_cases h : i=x
  · simp [sub,h]
  have n : (i == x) = false := by simpa using h
  simp [sub,List.lookup_cons,n,h]

def Fresh (s : Bool) (p : Formula) (f : MapN) (x y : ℕ) :=
  ∀ i, p.free s i → i ≠ x → sub f i ≠ y

variable {A : Type} [Primcodable A]

theorem pr_fresh {s : A → Bool} {p : A → Formula} {f : A → MapN} {x y : A → ℕ}
    (ps : Primrec s) (pp : Primrec p) (pf : Primrec f) (px : Primrec x) (py : Primrec y) :
    PrimrecPred (fun a => Fresh (s a) (p a) (f a) (x a) (y a)) := by
  have h : PrimrecRel (fun i a => ¬ ((p a).free (s a) i ∧ ¬i=x a ∧ sub (f a) i=y a)) :=
    (pr_free.comp (((ps.comp Primrec.snd).pair Primrec.fst).pair (pp.comp Primrec.snd)) |>.and
      ((Primrec.eq.comp Primrec.fst (px.comp Primrec.snd)).not.and
        (Primrec.eq.comp (pr_sub.comp (pf.comp Primrec.snd) Primrec.fst) (py.comp Primrec.snd)))).not
  refine (h.forall_mem_list.comp (Primrec.list_range.comp (pr_bound.comp pp)) Primrec.id).of_eq ?_
  intro a
  exact ⟨fun b i t u v => b _ (List.mem_range.mpr (free_lt t)) ⟨t,u,v⟩,
    fun b i _ k => b i k.1 k.2.1 k.2.2⟩

abbrev Ctx := MapN × MapN × Formula

def under (z : Ctx × Formula) : Ctx × Ctx :=
  let (f,g,q) := z.1
  let p := z.2
  let a := (fst p,fst q)
  (if op p = 3 then (f,g,inside q) else if op p = 4 then (f,g,left q) else
    if op p = 5 then (a::f,g,right q) else (f,a::g,right q), (f,g,right q))

theorem pr_under : Primrec under := by
  unfold under
  simp only [op,inside,left,right,fst,snd,arg]
  apply Primrec.pair
  · apply Primrec.ite
    · repeat' prc
    · repeat' prc
    · apply Primrec.ite
      · repeat' prc
      · repeat' prc
      · apply Primrec.ite <;> repeat' prc
  repeat' prc

def test (z : (Ctx × Formula) × List Bool) : Bool :=
  let (f,g,q) := z.1.1
  let p := z.1.2
  let b := z.2.getD 0 false
  if op p = 0 then decide (q = .eq (sub f (fst p)) (sub f (snd p))) else
  if op p = 1 then decide (q = .rel (fst p) (sub f (tag (snd p))) (sub f (val (snd p)))) else
  if op p = 2 then decide (q = .mem (sub f (fst p)) (sub g (snd p))) else
  if op p = 3 then decide (op q = 3) && b else
  if op p = 4 then decide (op q = 4) && b && z.2.getD 1 false else
  if op p = 5 then decide (op q = 5 ∧ Fresh false (right p) f (fst p) (fst q)) && b else
    decide (op q = 6 ∧ Fresh true (right p) g (fst p) (fst q)) && b

theorem pr_test : Primrec test := by
  unfold test
  simp only [op,right,fst,snd,arg]
  repeat' first | with_reducible apply pr_fresh | with_reducible apply pr_sub.comp | pr_b

variable {p q u v : Formula} {f g : ℕ → ℕ} {x y : ℕ}

theorem rn (p q : Formula) : Ren f g (.neg p) (.neg q) ↔ Ren f g p q :=
  ⟨by intro h; cases h; assumption, .neg⟩
theorem ra : Ren f g (.and p q) (.and u v) ↔ Ren f g p u ∧ Ren f g q v :=
  ⟨by intro h; cases h; constructor <;> assumption,fun h => .and h.1 h.2⟩
theorem re : Ren f g (.ex x p) (.ex y q) ↔
    (∀ i, p.free false i → i ≠ x → f i ≠ y) ∧ Ren (update f x y) g p q :=
  ⟨by intro h; cases h; constructor <;> assumption,fun h => .ex h.1 h.2⟩
theorem rs : Ren f g (.exSet x p) (.exSet y q) ↔
    (∀ i, p.free true i → i ≠ x → g i ≠ y) ∧ Ren f (update g x y) p q :=
  ⟨by intro h; cases h; constructor <;> assumption,fun h => .exSet h.1 h.2⟩

theorem pr_ren : PrimrecPred (fun z : Ctx × Formula =>
    Ren (sub z.1.1) (sub z.1.2.1) z.2 z.1.2.2) := by
  refine ⟨fun _ => Classical.propDecidable _,?_⟩
  apply fold _ under test pr_under pr_test
  rintro ⟨f,g,q⟩ p
  rw [Bool.eq_iff_iff,decide_eq_true_eq]
  cases p with
  | eq | rel | mem =>
    all_goals
      simp [test,op,fst,snd,arg,formulaCode,tag,val]
      constructor
      · rintro rfl; constructor
      · intro h; cases h; rfl
  | _ =>
    cases q <;>
      simp [test,calls,under,op,inside,left,right,fst,snd,arg,formulaCode,tag,val,read_code,Fresh,rn,ra,re,rs]
    all_goals intro h; cases h

theorem pr_numRen {p q : A → Formula} {x y : A → ℕ} (a : Primrec x) (b : Primrec y)
    (c : Primrec p) (d : Primrec q) : PrimrecPred (fun i => Ren (update id (x i) (y i)) id (p i) (q i)) := by
  refine (pr_ren.comp (((Primrec.list_cons.comp (a.pair b) (Primrec.const [])).pair
    ((Primrec.const []).pair d)).pair c)).of_eq ?_
  intro i
  rw [sub_cons]
  rfl

theorem pr_setRen {p q : A → Formula} {x y : A → ℕ} (a : Primrec x) (b : Primrec y)
    (c : Primrec p) (d : Primrec q) : PrimrecPred (fun i => Ren id (update id (x i) (y i)) (p i) (q i)) := by
  refine (pr_ren.comp (((Primrec.const []).pair
    ((Primrec.list_cons.comp (a.pair b) (Primrec.const [])).pair d)).pair c)).of_eq ?_
  intro i
  rw [sub_cons]
  rfl

end
end R5UpperChecker
