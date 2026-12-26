import R5UpperTranslationFlat

/-! 只在关系号上代入。原下降式、燃料下降式和目标式共用同一个带端点的树。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TranslateEnd
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy.ThreeSort
open GapStudy.ThreeSort.Arithmetic OmegaY.PTO.Gap R5UpperChecker
noncomputable section

def matrix (entry : ℕ → ℕ → Formula) (all ex : ℕ → Formula → Formula)
    (eq : ℕ → ℕ → Formula) (succ edge : Formula) : Formula :=
  all 0 (ex 1 (.and (entry 0 1) (.and (all 2 (.imp (entry 0 2) (eq 1 2)))
    (ex 2 (ex 3 (.and succ (.and (entry 2 3) edge)))))))

def lookup (i x : ℕ) : Formula :=
  .ex 4 (.and (.mem 4 0) (.and (.rel 2 4 i) (.rel 3 4 x)))

def inside (b : Bool) (x : ℕ) : Formula := if b then .rel 0 x x else .eq x x

def link (b : Bool) : Formula := .and (inside b 3) (.and (inside b 1) (.rel 1 3 1))

def template (b : Bool) : Formula := .neg (.exSet 0
  (matrix lookup Formula.all Formula.ex Formula.eq (.rel 4 0 2) (link b)))

noncomputable def subst (u : ℕ → ℕ) : Formula → Formula
  | .eq i j => .eq i j
  | .rel k i j => .rel (u k) i j
  | .mem i j => .mem i j
  | .neg p => .neg (subst u p)
  | .and p q => .and (subst u p) (subst u q)
  | .ex i p => .ex i (subst u p)
  | .exSet i p => .exSet i (subst u p)

noncomputable def low (u : ℕ → ℕ) : Low → Low
  | .eq i j => .eq i j
  | .rel k i j => .rel (u k) i j
  | .mem i j => .mem i j
  | .elem i j => .elem i j
  | .neg p => .neg (low u p)
  | .and p q => .and (low u p) (low u q)
  | .all k p => .all k (low u p)
def tagged (u : ℕ → ℕ) (k : ℕ) := if k < 5 then k else 5 + u (k-5)

theorem embed_subst (u : ℕ → ℕ) (p : Formula) (f g : ℕ → ℕ) :
    embed (subst u p) f g = low u (embed p f g) := by
  induction p generalizing f g <;> simp only [subst,embed,low, *]

theorem depth (u : ℕ → ℕ) (p : Low) : Tagged.lowDepth (low u p) = Tagged.lowDepth p := by
  induction p <;> simp only [low,Tagged.lowDepth, *]

theorem width (u : ℕ → ℕ) (p : Low) : Tagged.lowWidth (low u p) = Tagged.lowWidth p := by
  induction p <;> simp only [low,Tagged.lowWidth, *]

theorem tag_small (u : ℕ → ℕ) {k : ℕ} (h : k < 5) : tagged u k = k := if_pos h

theorem sub_code (u : ℕ → ℕ) (p : Low) (s : Tagged.Slots) :
    subst (tagged u) (Tagged.lowCode p s) = Tagged.lowCode (low u p) s := by
  induction p generalizing s with
  | rel k i j =>
    have e : tagged u (5+k) = 5 + u k := by simp [tagged]
    simp only [Tagged.lowCode,low,subst,e]
  | all k p ih =>
    have h : Tagged.KindIndex k < 5 := by cases k <;> decide
    simp only [low,Tagged.lowCode,depth,Tagged.sortedAll,Formula.all,Formula.imp,
      Tagged.tag,subst,tag_small u h,ih]
  | _ => simp (disch:=decide) only [Tagged.lowCode,low,subst,tag_small, *]

theorem sub_guard (u : ℕ → ℕ) (s : Tagged.Slots) (n : ℕ) :
    subst (tagged u) (Tagged.guards s n) = Tagged.guards s n := by
  induction n <;> simp (disch:=decide) only [Tagged.guards,Tagged.tag,subst,tag_small, *]

theorem lift_subst (u : ℕ → ℕ) (p : Formula) :
    subst (tagged u) (liftFormula p) = liftFormula (subst u p) := by
  simp only [liftFormula,Tagged.statement,Tagged.depth,Tagged.width,Tagged.code,
    Formula.imp,subst,sub_guard,embed_subst,sub_code,depth,width]

def symbols {α : Type} (d r l s j : α) : ℕ → α
  | 0 => d
  | 1 => r
  | 2 => l
  | 3 => s
  | _ => j

def dom {α : Type} (b : Bool) (d : α) : Option α := if b then some d else none

theorem template_subst (b : Bool) (d r : ℕ) :
    subst (symbols d r Raw.fstIndex Raw.sndIndex Raw.succIndex) (template b) =
      (Descent.descending (dom b d) r).neg := by
  cases b <;> rfl

theorem actual_lift (b : Bool) (d r : ℕ) :
    subst (tagged (symbols d r Raw.fstIndex Raw.sndIndex Raw.succIndex))
      (liftFormula (template b)) = R5AdmissibleRoot.NoPath (dom b d) r := by
  rw [lift_subst,template_subst]; rfl

end
end R5TranslateEnd
