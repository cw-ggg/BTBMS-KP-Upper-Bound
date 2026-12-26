import R5TranslateVerifiedNode

/-! 七种构造、量词入栈和严格变小的受检调用。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5TranslateVerified
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5UpperChecker R5UpperKB.Machine
open R5UpperTranslation Encodable Denumerable
open Raw (PR PRPred Func)
open Nat.Partrec (Code)
noncomputable section
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
local notation "M" => RawModel.standardModel
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic

theorem fit_std (l : ℕ) (e : Context) (p : Formula) :
    Fits M l (encode e) (formulaCode p) ↔ ceiling p e < l := by
  rw [Fits,cap_std]; exact and_iff_right_of_imp (fun h => (le_ceiling e p).trans_lt h)

theorem quant_std (s : Bool) (n l : ℕ) (e : Context) (x : ℕ) (b : Formula)
    (h : ceiling (if s then Formula.exSet x b else Formula.ex x b) e < l) :
    Quant M s n l (encode e) (formulaCode (if s then Formula.exSet x b else Formula.ex x b)) x
      (formulaCode b) := by
  unfold Quant
  simp only [dep_std,T.succ_std,ext_std,fit_std,update_std,wid_std,out_std,true_and]
  cases s <;> simp only [Bool.false_eq_true,↓reduceIte,ceiling,max_lt_iff] at h ⊢
  all_goals
    refine ⟨rfl,h.2,?_,?_⟩
    · simp [raw,bind,embed,Tagged.lowWidth]
    · simp only [body,raw,bind,embed,Tagged.lowCode,depth_eq,Tagged.lowDepth,idx_cons,Bool.false_eq_true,↓reduceIte]
      simp only [show ∀ s i, slots (push s 0 i) = (slots s).push .num i from fun s i => push_slots s .num i,
        show ∀ s i, slots (push s 1 i) = (slots s).push .real i from fun s i => push_slots s .real i,
        Tagged.sortedAll,Tagged.tag,Tagged.KindIndex,Formula.all,Formula.imp,formulaCode,neg,gen,ex,imp,Rel,
        T.pair_std,num_std,show ∀ n : ℕ, n+1+1 = n+2 from fun _ => rfl]

theorem node_std (n l : ℕ) (e : Context) (p : Formula) (hn : formulaCode p < n)
    (h : ceiling p e < l) : Node M n l (encode e) (formulaCode p) := by
  have pair {a b : ℕ} (j : Nat.pair a b < n) :=
    And.intro ((Nat.left_le_pair a b).trans_lt j) ((Nat.right_le_pair a b).trans_lt j)
  have atom (a b : ℕ) : max a b + 1 = max (a+1) (b+1) := by omega
  unfold Node
  dsimp only
  cases p with
  | eq x y =>
    have sh : (formulaCode (.eq x y)).unpair = (0,Nat.pair x y) := by rw [formulaCode,Nat.unpair_pair]
    simp only [proj₁,proj₂,tag,val,sh,Nat.unpair_pair,num_std]
    have i := pair (pair (a:=0) (b:=Nat.pair x y) hn).2
    refine .inl ⟨trivial,(ar_std _).mpr trivial,?_,i.1,i.2,?_,?_⟩
    · rw [dep_std]; rfl
    · rw [maxEq_std,wid_std,lev_std,lev_std]; exact atom _ _
    · simp only [out_std,dst_std]
      simp only [body,raw,embed,Tagged.lowCode,formulaCode,Eqn,T.pair_std,num_std,dest,level,↓reduceIte,Bool.false_eq_true]
  | rel a x y =>
    have sh : (formulaCode (.rel a x y)).unpair = (1,Nat.pair a (Nat.pair x y)) := by rw [formulaCode,Nat.unpair_pair]
    simp only [proj₁,proj₂,tag,val,sh,Nat.unpair_pair,num_std]
    have i := pair (pair (pair (a:=1) (b:=Nat.pair a (Nat.pair x y)) hn).2).2
    refine .inr (.inl ⟨trivial,(ar_std _).mpr trivial,?_,i.1,i.2,?_,?_⟩)
    · rw [dep_std]; rfl
    · rw [maxEq_std,wid_std,lev_std,lev_std]; exact atom _ _
    · rw [out_std,dst_std,dst_std]
      simp only [body,raw,embed,Tagged.lowCode,Nat.add_comm 5 a]; rfl
  | mem x y =>
    have sh : (formulaCode (.mem x y)).unpair = (2,Nat.pair x y) := by rw [formulaCode,Nat.unpair_pair]
    simp only [proj₁,proj₂,tag,val,sh,Nat.unpair_pair,num_std]
    have i := pair (pair (a:=2) (b:=Nat.pair x y) hn).2
    refine .inr (.inr (.inl ⟨trivial,(ar_std _).mpr trivial,?_,i.1,i.2,?_,?_⟩))
    · rw [dep_std]; rfl
    · rw [maxEq_std,wid_std,lev_std,lev_std]; exact atom _ _
    · simp only [out_std,dst_std]
      simp only [body,raw,embed,Tagged.lowCode,formulaCode,Rel,T.pair_std,num_std,dest,level,↓reduceIte,Bool.false_eq_true]
  | neg p =>
    have sh : (formulaCode (.neg p)).unpair = (3,formulaCode p) := by rw [formulaCode,Nat.unpair_pair]
    simp only [proj₁,proj₂,tag,val,sh,num_std]
    rw [ceiling] at h
    have a := (max_lt_iff.mp h).2
    refine .inr (.inr (.inr (.inl ⟨trivial,?_,(fit_std _ _ _).mpr a,?_,?_,?_⟩)))
    · rw [ar_std,ar_std]; rfl
    · rw [dep_std,dep_std]; rfl
    · rw [wid_std,wid_std]; rfl
    · simp only [out_std]
      simp only [body,raw,embed,Tagged.lowCode,formulaCode,neg,T.pair_std,num_std]
  | and p q =>
    have sh : (formulaCode (.and p q)).unpair = (4,Nat.pair (formulaCode p) (formulaCode q)) := by rw [formulaCode,Nat.unpair_pair]
    simp only [proj₁,proj₂,tag,val,sh,Nat.unpair_pair,num_std]
    rw [ceiling] at h
    have a := max_lt_iff.mp (max_lt_iff.mp h).2
    refine .inr (.inr (.inr (.inr (.inl ⟨trivial,?_,(fit_std _ _ _).mpr a.1,
      (fit_std _ _ _).mpr a.2,?_,?_,?_⟩))))
    · rw [ar_std,ar_std,ar_std]; rfl
    · simp only [maxEq_std,dep_std,height]
    · simp only [maxEq_std,wid_std,raw,embed,Tagged.lowWidth]
    · simp only [out_std]
      simp only [body,raw,embed,Tagged.lowCode,formulaCode,Con,T.pair_std,num_std]
  | ex x p =>
    have sh : (formulaCode (.ex x p)).unpair = (5,Nat.pair x (formulaCode p)) := by rw [formulaCode,Nat.unpair_pair]
    simp only [proj₁,proj₂,tag,val,sh,Nat.unpair_pair,num_std]
    have i := pair (pair (a:=5) (b:=Nat.pair x (formulaCode p)) hn).2
    refine .inr (.inr (.inr (.inr (.inr (.inl ⟨trivial,?_,i.1,quant_std false n l e x p h⟩)))))
    rw [ar_std,ar_std]; rfl
  | exSet x p =>
    have sh : (formulaCode (.exSet x p)).unpair = (6,Nat.pair x (formulaCode p)) := by rw [formulaCode,Nat.unpair_pair]
    simp only [proj₁,proj₂,tag,val,sh,Nat.unpair_pair,num_std]
    have i := pair (pair (a:=6) (b:=Nat.pair x (formulaCode p)) hn).2
    refine .inr (.inr (.inr (.inr (.inr (.inr ⟨trivial,?_,i.1,quant_std true n l e x p h⟩)))))
    rw [ar_std]; exact id

end
end R5TranslateVerified
