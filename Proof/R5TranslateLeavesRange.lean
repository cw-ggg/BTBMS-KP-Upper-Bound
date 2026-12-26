import R5TranslateLeavesFuel
import R5UpperTranslationLayer

/-! 原测试在同一初段的同时规格。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5TranslateLeaves
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5UpperTranslation R5UpperKB.Machine
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open R5AdmissibleModel R5UpperKB
open Nat.Partrec (Code)
noncomputable section
local notation "M" => RawModel.standardModel

variable {α : Type} [LinearOrder α] [_root_.Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)

omit [LinearOrder α] [_root_.Zero α] in
theorem raw_unique (a b : Raw W) : a = b := by
  have z : a.zero = b.zero := (b.zero_graph a.zero a.zero).mp ((a.zero_graph _ _).mpr rfl)
  have s : a.S = b.S := funext fun x => (b.succ_graph x _).mp ((a.succ_graph _ _).mpr rfl)
  have l : a.left = b.left := funext fun x => (b.fst_graph x _).mp ((a.fst_graph _ _).mpr rfl)
  have r : a.right = b.right := funext fun x => (b.snd_graph x _).mp ((a.snd_graph _ _).mpr rfl)
  have p : a.pair = b.pair := by
    funext x y
    have e := b.pair_unpair (a.pair x y)
    rw [← l,← r,a.left_pair,a.right_pair] at e
    exact e.symm
  have f : a.lookup = b.lookup := funext fun x => (b.lookup_graph x _).mp ((a.lookup_graph _ _).mpr rfl)
  have g : a.run = b.run := funext fun c => funext fun x => funext fun y =>
    propext ((a.graph c x y).symm.trans (b.graph c x y))
  cases a with
  | mk k => cases k; cases b with
    | mk k => cases k; simp only at z s l r p f g; subst_vars; rfl

variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}

theorem layer_pair [LinearOrder (N L)] [_root_.Zero (N L)] (A : RawModel (E L)) : PairLaw A := by
  letI : Nonempty (N L) := ⟨A.zero⟩
  obtain ⟨a,_,_,_,_,p⟩ := (Bare.Reglue.arithmetic L.original).pa
  rwa [raw_unique a A.toRaw] at p

def erase (c d : T) : B :=
  ((plain (pairC c d)).eq (pairC (plain c) (plain d))).and
  (((plain (compC c d)).eq (compC (plain c) (plain d))).and
  (((plain (precC c d)).eq (precC (plain c) (plain d))).and
  ((plain (searchC c)).eq (T.lit 0))))

theorem erase_std (c d : T) (z : ℕ) : (erase c d).holds M z := by
  simp only [erase,B.and,T.eq,plain_std,pair_std,comp_std,prec_std,search_std,text_index,
    PAWord.lit_get,RawSyntax.plain]
  exact ⟨trivial,trivial,trivial,rfl⟩

def cert : Q :=
  let z := T.id
  let a := z.l.l
  let b := z.l.r
  let c := z.r.l
  let d := z.r.r
  (Q.atom (PAWord.checkedAt z)).and ((Q.atom (PAWord.splitAt z)).and
    ((Q.atom (erase z.l z.r)).and (laws a.l a.r b.l b.r c.l c.r d.l d.r)))

theorem cert_std (z : ℕ) : cert.holds M z :=
  ⟨PAWord.checked_std _ _,PAWord.split_std _ _,erase_std _ _ _,laws_std _ _ _ _ _ _ _ _ _⟩

/-- `Full` 不要求存在标准长度界。`First` 明列未能消除的反例。 -/
def Full := ∀ z, cert.holds R z
def First (b : α) := Large R b ∧ ¬cert.holds R b ∧ ∀ z, z < b → cert.holds R z

theorem dichotomy (hp : PairLaw R) : Full R ∨ ∃ b, First R b :=
  spill R (cert.ad _) (fun n => cert.push R hp n (cert_std n))

theorem initial (hp : PairLaw R) (ns : ∃ x, Large R x) :
    ∃ b, Large R b ∧ ∀ z, z ≤ b → cert.holds R z := by
  rcases dichotomy R hp with h|⟨b,m,_,a⟩
  · obtain ⟨b,m⟩ := ns
    exact ⟨b,m,fun z _ => h z⟩
  obtain ⟨c,k,i⟩ := large_before R m
  exact ⟨c,k,fun z e => a z (lt_of_le_of_lt e i)⟩

open OneY.PairPTO.ACA.Second GapStudy.ThreeSort.Arithmetic

def lifted (p : Formula) := num R (formulaCode (liftFormula p))
def inst (x : α) := (PAWord.sentence T.id.l T.id.r).get R x

def Branch (u : α) :=
  let p := R.left u
  let x := R.left (R.right u)
  let y := R.left (R.right (R.right u))
  let b := R.left (R.right (R.right (R.right u)))
  (x = R.zero ∧ p = lifted R (liftF PA.axiomPair)) ∨
  (∃ k, x = R.S k ∧ p = PAWord.liftP.val R (inst R k)) ∨
  p = PAWord.ind.get R u ∨
  (Run R PAWord.arithmetic b ∧ ¬Free R true y b ∧
    p = PAWord.liftP.val R ((PAWord.comp T.id.r.l T.id.r.r.l T.id.r.r.r.l).get R u))

theorem left_small (u : α) : R.left u ≤ u := by
  have h := R.left_le (R.left u) (R.right u)
  rw [R.pair_unpair,R.less] at h
  exact le_of_not_gt h

theorem right_small (u : α) : R.right u ≤ u := by
  have h := R.right_le (R.left u) (R.right u)
  rw [R.pair_unpair,R.less] at h
  exact le_of_not_gt h

theorem lift_num (hp : PairLaw R) (p : Formula) :
    PAWord.liftP.val R (num R (formulaCode p)) = lifted R p := by
  rw [prog_num R hp,R5UpperChecker.read_code]; rfl

theorem pa_zero (hp : PairLaw R) : PAWord.liftP.val R (PAWord.pa.val R R.zero) =
    lifted R (liftF PA.axiomPair) := by
  change PAWord.liftP.val R (PAWord.pa.val R (num R 0)) = _
  rw [prog_num R hp,lift_num R hp,paAt]

open R5UpperChecker (pr_number)
theorem checked_iff (hp : PairLaw R) (u : α) (scope : ∀ z, z ≤ u → cert.holds R z)
    (p : IsCode R (R.left u)) (b : IsCode R (R.left (R.right (R.right (R.right u))))) :
    Run R (leafTest pr_number) u ↔ Branch R u := by
  have test : (PAWord.checkedAt T.id).holds R u := (scope u le_rfl).1
  have test' : Run R (leafTest pr_number) u ↔ (PAWord.casesAt T.id).holds R u := test ⟨p,b⟩
  rw [test']
  let x := R.left (R.right u)
  have atSucc {k} (e : x = R.S k) : PAWord.pa.val R x = inst R k := by
    have a : k < x := by rw [e,R.s]; exact R.M.lt_next _
    have d := scope k (a.le.trans ((left_small R _).trans (right_small R _)))
    rw [e]; exact d.2.1
  have atZero (e : x = R.zero) : PAWord.liftP.val R (PAWord.pa.val R x) =
      lifted R (liftF PA.axiomPair) := by rw [e,pa_zero R hp]
  have eq (q : α) : q = PAWord.liftP.val R (PAWord.pa.val R x) ↔
      (x = R.zero ∧ q = lifted R (liftF PA.axiomPair)) ∨
      ∃ k, x = R.S k ∧ q = PAWord.liftP.val R (inst R k) := by
    constructor
    · intro h
      rcases R.cases_num x with a|⟨k,e⟩
      · exact .inl ⟨a,h.trans (atZero a)⟩
      exact .inr ⟨k,e,by rw [h,atSucc e]⟩
    rintro (⟨a,h⟩|⟨k,a,h⟩)
    · rw [atZero a,h]
    rw [atSucc a,h]
  constructor
  · rintro (a|h)
    · exact ((eq _).mp a).elim Or.inl (fun e => .inr (.inl e))
    exact .inr (.inr h)
  rintro (a|b|h)
  · exact .inl ((eq _).mpr (.inl a))
  · exact .inl ((eq _).mpr (.inr b))
  exact .inr h

theorem lit_lift (z : α) (p : Formula) : (T.lit (formulaCode (liftFormula p))).get R z = lifted R p := rfl
theorem ind_code (z : α) : PAWord.ind.get R z = lifted R (inductionOn lessIndex) :=
  lit_lift R z _

theorem row_number {h i : α} (ok : Check R h) (atRow : i < R.S (top R h)) (hp : PairLaw R) :
    (Run R (leafTest pr_number) (slot R h i) ↔ Branch R (slot R h i)) ∨
    ∃ b, First R b ∧ b ≤ slot R h i := by
  have row := ok.step R atRow
  have e := checked_iff R hp (slot R h i) (p:=row.1.1) (b:=row.2.1.1)
  rcases dichotomy R hp with all|⟨b,a⟩
  · exact .inl (e (fun z _ => all z))
  rcases lt_or_ge (slot R h i) b with t|t
  · exact .inl (e (fun z l => a.2.2 z (lt_of_le_of_lt l t)))
  exact .inr ⟨b,a,t⟩

theorem accepted_number [LinearOrder (N L)] [_root_.Zero (N L)] (A : RawModel (E L))
    {h i : N L} (ok : Accepted L D h) (atRow : i < A.S (top A h)) :
    (Run A (leafTest pr_number) (slot A h i) ↔ Branch A (slot A h i)) ∨
    ∃ b, First A b ∧ b ≤ slot A h i :=
  row_number A ((accepted L A _).mp ok) atRow (layer_pair A)

/-- 同一首个反例以下，可以直接用 `checked_iff` 而无需外部公式见证。 -/
theorem below_first (hp : PairLaw R) {b h i : α} (bad : First R b)
    (ok : Check R h) (atRow : i < R.S (top R h)) (small : slot R h i < b) :
    Run R (leafTest pr_number) (slot R h i) ↔ Branch R (slot R h i) :=
  checked_iff R hp _ (fun z l => bad.2.2 z (lt_of_le_of_lt l small))
    (ok.step R atRow).1.1 (ok.step R atRow).2.1.1
end
end R5TranslateLeaves
