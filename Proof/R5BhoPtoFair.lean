import R5KZeroStrict

/-! 以同一个程序读取所有键长及带数。沿用 Phyrion1343/WO-PTO-Lean
OneYTruth.OmegaPTO.FairSumPR、FormulaFair 的编码（Apache-2.0）。 -/
set_option autoImplicit false
namespace R5BhoPto
open OmegaY OmegaY.PTO Fair Fair.Code OneY.PairPTO OneY.PairPTO.ACA R5KZero Ordinal
open scoped Classical

abbrev Param := ℕ × ℕ

theorem initial : Primrec (fun a : Param => data (start a.1 (a.2+1))) := by
  apply store_pr (K:=Prod.fst) Primrec.fst (r:=fun a : Param => a.2+1) (n:=fun _ => 2)
    (f:=fun _ => id) (M:=fun a => seed a.1 (a.2+1)) (Primrec.succ.comp Primrec.snd)
    (Primrec.const _) Primrec₂.right
  have a : Primrec (fun z : Atom × Param => z.1) := Primrec.fst
  have b := Primrec.snd.comp a
  have c := Primrec.snd.comp b
  have t := Coordinates.packed (fun z : Atom × Param => z.2.1) (Primrec.fst.comp b)
  exact (Primrec.nat_lt.comp (Primrec.fst.comp a) (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))).and
    ((t.fits (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp c)).and
      ((Primrec.eq.comp (Primrec.fst.comp c) (Primrec.const 0)).and
        (Primrec.eq.comp (Primrec.snd.comp c) (Primrec.const 1))))

theorem step : Primrec₂ (fun a : Param => fun p : ℕ × Data => advance a.1 a.2 p.1 p.2) := by
  have a := Source.Code.primrec_schedule.comp
    (show Primrec (fun z : Param × ℕ × Data => z.2.1) from Primrec.fst.comp Primrec.snd)
  have b := Primrec.snd.comp a
  have c := Primrec.snd.comp b
  have h := Primrec.snd.comp (Primrec.snd : Primrec (fun z : Param × ℕ × Data => z.2))
  have k := Primrec.fst.comp (Primrec.fst : Primrec (fun z : Param × ℕ × Data => z.1))
  have r := Primrec.succ.comp (Primrec.snd.comp (Primrec.fst : Primrec (fun z : Param × ℕ × Data => z.1)))
  have i := Primrec.fst.comp a
  have t := Coordinates.packed (fun z : Param × ℕ × Data => z.1.1) (Primrec.fst.comp b)
  have x := Primrec.fst.comp c
  have y := Primrec.snd.comp c
  exact Primrec₂.mk (Primrec.ite (enabled_pr k h i t x y) (apply_pr k r h i t x y)
    (apply_pr k r h (Primrec.const 0) (Coordinates.highKey _) (Primrec.const 0) (Primrec.const 1)))

theorem stages : Primrec₂ (fun a : Param => fun t => data (atTime a.1 a.2 t)) := by
  refine (Primrec.nat_rec initial step).of_eq ?_
  intro a t
  induction t with
  | zero => rfl
  | succ t ih =>
    change advance a.1 a.2 t (Nat.rec (motive:=fun _ => Data)
      (data (start a.1 (a.2+1))) (advance a.1 a.2) t) = _
    rw [ih]
    exact execute_eq (run a.1 a.2 t) (Source.schedule t)

/-- 不同参数的行之间无边，供 Separation.small 同时归纳。 -/
def rows (x y : ℕ) := x.unpair.1 = y.unpair.1 ∧
  Fair.Lt x.unpair.1.unpair.1 x.unpair.1.unpair.2 x.unpair.2 y.unpair.2

theorem rows_pr : PrimrecRel rows := by
  have a := Primrec.unpair.comp (Primrec.fst (α:=ℕ) (β:=ℕ))
  have b := Primrec.unpair.comp (Primrec.snd (α:=ℕ) (β:=ℕ))
  have x := Primrec.snd.comp a
  have y := Primrec.snd.comp b
  have h := stages.comp (Primrec.unpair.comp (Primrec.fst.comp a)) (Primrec.nat_max.comp x y)
  refine (Primrec.eq.comp (Primrec.fst.comp a) (Primrec.fst.comp b)).and ?_
  apply (Primrec.nat_lt.comp (pr_pos.comp h x) (pr_pos.comp h y)).of_eq
  rintro ⟨u,v⟩
  have l := born u.unpair.1.unpair.1 u.unpair.1.unpair.2 (max u.unpair.2 v.unpair.2)
  rw [pos_data (lt_of_le_of_lt (le_max_left _ _) l),pos_data (lt_of_le_of_lt (le_max_right _ _) l)]
  exact (lt_iff _ _ _ _).symm

theorem rows_ranked : Ranked omegaType rows := by
  refine ⟨fun x => typein (Fair.Lt x.unpair.1.unpair.1 x.unpair.1.unpair.2) x.unpair.2,?_,?_⟩
  · rintro x y ⟨e,h⟩
    dsimp only
    rw [←e]
    exact (typein_lt_typein _).mpr h
  exact fun _ => (typein_lt_type _ _).trans ((fixed_fair_lt _ _).trans (rho_lt _))

def seen (x y t : ℕ) := Sentence.SeenAtom x.unpair.1.unpair.1 x.unpair.1.unpair.2 (x.unpair.2,y) t
def atoms (x y : ℕ) := ∃ t, seen x y t

theorem atoms_re : REPred (fun z : ℕ × ℕ => atoms z.1 z.2) := by
  have a := Primrec.unpair.comp (Primrec.fst.comp (Primrec.fst (α:=ℕ × ℕ) (β:=ℕ)))
  have b := Primrec.unpair.comp (Primrec.snd.comp a)
  have c := Primrec.unpair.comp (Primrec.snd.comp (Primrec.fst (α:=ℕ × ℕ) (β:=ℕ)))
  have d := Primrec.unpair.comp (Primrec.fst.comp a)
  have check : PrimrecPred (fun z : (ℕ × ℕ) × ℕ => seen z.1.1 z.1.2 z.2) :=
    (enabled_pr (Primrec.fst.comp d) (stages.comp d Primrec.snd) (Primrec.fst.comp b)
      (Coordinates.numeric _ (Primrec.snd.comp b)) (Primrec.fst.comp c) (Primrec.snd.comp c)).of_eq
      (fun _ => enabled_data)
  have f : Partrec (fun z : ℕ × ℕ => Nat.rfind fun i => Part.some (decide (seen z.1 z.2 i))) :=
    Partrec.rfind check.computablePred.decide.partrec
  refine f.dom_re.of_eq fun z => ?_
  constructor
  · intro h
    obtain ⟨i,hi,_⟩ := Nat.rfind_dom.mp h
    exact ⟨i,of_decide_eq_true (Part.mem_some_iff.mp hi).symm⟩
  · rintro ⟨i,hi⟩
    exact Nat.rfind_dom.mpr ⟨i,Part.mem_some_iff.mpr (decide_eq_true hi).symm,fun _ => trivial⟩
end R5BhoPto
