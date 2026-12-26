import R5TranslateEvalRun
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateEval
open OneY.PairPTO OneY.PairPTO.ACA R5UpperTranslation R5UpperKB.Machine
open R5TranslateVerified (twice twice_zero twice_succ pr_twice plainProg Plain)
open Raw (PR PRPred Func Pred)
open Nat.Partrec (Code)
open scoped Classical
noncomputable section
local notation "M" => RawModel.standardModel
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
open R5TranslateLeaves (T B)
open R5TranslateLeaves (PairLaw num_pair num_inj)

theorem J_num (hp : PairLaw R) (a b : Code) :
    J R (num R (indexOf a)) (num R (indexOf b)) = num R (indexOf (.pair a b)) := by
  have h : ∀ n, twice R (num R n) = num R (twice M n) := by
    intro n
    induction n with
    | zero => rw [num,twice_zero,R5TranslateVerified.twice_std]; rfl
    | succ n ih =>
      rw [num,twice_succ,ih,show n+1=(M).S n from rfl,twice_succ]; rfl
  rw [← J_std,J,J,num_pair R hp,block,block]
  change twice R (twice R (num R (Nat.pair (indexOf a) (indexOf b)+1))) = _
  rw [h,h]; rfl

theorem I_num (hp : PairLaw R) (a b : Code) :
    I R (num R (indexOf a)) (num R (indexOf b)) = num R (indexOf (.prec a b)) := by
  rw [I,J_num R hp,← I_std,I,J_std]; rfl

theorem C_num (hp : PairLaw R) (a b : Code) :
    C R (num R (indexOf a)) (num R (indexOf b)) = num R (indexOf (.comp a b)) := by
  rw [C,I_num R hp,← C_std,C,I_std]; rfl

theorem S_num (a : Code) : S R (num R (indexOf a)) = num R (indexOf (.rfind' a)) := by
  have h : ∀ n, twice R (num R n) = num R (twice M n) := by
    intro n
    induction n with
    | zero => rw [num,twice_zero,R5TranslateVerified.twice_std]; rfl
    | succ n ih =>
      rw [num,twice_succ,ih,show n+1=(M).S n from rfl,twice_succ]; rfl
  rw [← S_std,S,S,block,block,show R.S (num R (indexOf a))=num R (indexOf a+1) from rfl,h,h]; rfl

theorem ad_iff {p q : α → Prop} (h : Geo.Ad R.M p) (e : Geo.Ad R.M q) :
    Geo.Ad R.M (fun i => p i ↔ q i) :=
  ((h.imp e).and (e.imp h)).of_eq (fun _ => iff_iff_implies_and_implies.symm)

theorem text (hp : PairLaw R) (c : Code) (x y : α) :
    run R (num R (indexOf c)) x y ↔ R.run c x y := by
  induction c generalizing x y with
  | zero => exact (run0 R _ _).trans (R.zero_eq _ _).symm
  | succ => exact (run1 R _ _).trans (R.succ_eq _ _).symm
  | left => exact (run2 R _ _).trans (R.left_eq _ _).symm
  | right => exact (run3 R _ _).trans (R.right_eq _ _).symm
  | pair a b ha hb => simp only [← J_num R hp,runJ,ha,hb,R.pair_eq]
  | comp a b ha hb => simp only [← C_num R hp,runC,ha,hb,R.comp_eq]
  | rfind' c hc =>
    obtain ⟨z,i,rfl⟩ : ∃ z i, R.pair z i = x := ⟨_,_,R.pair_unpair _⟩
    simp only [← S_num,runS,hc,R.rfind_eq,R.less]
  | prec a b ha hb =>
    obtain ⟨z,i,rfl⟩ : ∃ z i, R.pair z i = x := ⟨_,_,R.pair_unpair _⟩
    rw [← I_num R hp]
    have d : Geo.Ad R.M (fun j => ∀ v, run R (I R (num R (indexOf a)) (num R (indexOf b)))
        (R.pair z j) v ↔ R.run (.prec a b) (R.pair z j) v) := by
      apply R.M.all
      intro p q h g
      exact ad_iff R (ad_run R (R.M.K _) (pair_fn R (R.M.K _) h) g)
        (R.run_def _ (pair_fn R (R.M.K _) h) g)
    refine R.M.ind d ?_ ?_ i y
    · intro v; rw [← R.z,runI0,ha,R.prec_zero]
    intro j ih v
    simp only [← R.s,runIS,ih,hb,R.prec_succ]

theorem agrees (hp : PairLaw R) (k : ℕ) (x y : α) :
    (∃t, Yes R P (num R k) x y t) ↔ W k x y := by
  obtain ⟨c,rfl⟩ : ∃ c, indexOf c = k := ⟨_,R5TranslateLeaves.index_text k⟩
  exact (exists_congr (yes R _ _ _)).trans ((text R hp c _ _).trans (R.test c _ _).symm)

theorem equal (a b : α) : R.run Raw.equalCode (R.pair a b) R.one ↔ a=b := by
  have e := ((R.test (Raw.runCode .left) (R.pair a a) b).symm.trans
    (R.graph .left _ _)).trans (R.left_eq _ _)
  rw [Raw.runCode,R.comp_eval (R.pair_eval ((R.comp_eval (R.left_eval (R.pair a a) b)).mpr
    (R.left_eval a a)) (R.right_eval _ _)),R.left_pair] at e
  exact e.trans eq_comm

def name (k : α) := C R (num R (indexOf Raw.equalCode)) (J R (C R k (num R 2)) (num R 3))

theorem exposed (hp : PairLaw R) (k x y : α) : (∃t, Yes R P (name R k) x y t) ↔ run R k x y := by
  refine (exists_congr (yes R _ _ _)).trans ?_
  change run R (name R k) (R.pair x y) R.one ↔ _
  simp only [name,runC,runJ,run2,run3,R.left_pair,R.right_pair,exists_eq_left]
  constructor
  · rintro ⟨_,⟨u,v,p,rfl,rfl⟩,q⟩
    rw [text R hp,equal] at q; exact q ▸ p
  intro h
  exact ⟨_,⟨_,_,h,rfl,rfl⟩,(text R hp _ _ _).mpr ((equal R y y).mpr rfl)⟩
end
end R5TranslateEval
