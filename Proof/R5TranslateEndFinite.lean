import R5TranslateEndPool
import R5TranslatePoolAtom

/-! 把外部有限种关系展开编成图的局部原子判定。同号的多份记录并存。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5TranslateEnd
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5UpperTranslation R5UpperKB R5TranslatePool
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}

structure Catalogue (L : Layer V) (base : Obj V) where
  formula : ℕ → Formula
  slots : ℕ → Obj V → Obj V → ℕ → Obj V
  matrix : ∀ k, Matrix false (formula k)
  fits : ∀ k i j l, slots k i j l = i ∨ slots k i j l = j ∨ Mem (inL V) (slots k i j l) base
  terms : ∀ {X : Type} {Γ : Set (X → Obj V)} {i j : X → Obj V}, Term Γ i → Term Γ j →
    ∀ k l, Term Γ (fun x => slots k (i x) (j x) l)
  bounded : ∀ k, formula (k+9) = formula 9 ∧ slots (k+9) = slots 9

variable {base : Obj V} (C : Catalogue L base)

def Catalogue.atom (n : Obj V) (k : ℕ) (i j f : Obj V) :=
  R5UpperTruth.Build (inL V) n (C.slots k i j) (C.formula k) f

def Catalogue.line (u : ℕ → N L) (k : ℕ) (n a i j f : Obj V) :=
  a = (u k).val ∧ InBuild L n (C.slots k i j) (C.formula k) f

theorem Catalogue.line_def (u : ℕ → N L) (k : ℕ) {X : Type} {Γ : Set (X → Obj V)}
    {n a i j f : X → Obj V} (p : Term Γ n) (q : Term Γ a) (r : Term Γ i) (s : Term Γ j)
    (t : Term Γ f) : Def (inL V) Γ (fun x => C.line u k (n x) (a x) (i x) (j x) (f x)) :=
  (Def.eq q (.const _)).and (inBuild_def L _ p t (C.terms r s k))

theorem Catalogue.finite_def (u : ℕ → N L) (b : ℕ) {X : Type} {Γ : Set (X → Obj V)}
    {n a i j f : X → Obj V} (p : Term Γ n) (q : Term Γ a) (r : Term Γ i) (s : Term Γ j)
    (t : Term Γ f) : Def (inL V) Γ (fun x => ∃k, k ≤ b ∧ C.line u k (n x) (a x) (i x) (j x) (f x)) := by
  induction b with
  | zero => simpa only [Nat.le_zero,exists_eq_left] using C.line_def u 0 p q r s t
  | succ b ih =>
    apply (ih.or (C.line_def u (b+1) p q r s t)).congr
    intro x
    constructor
    · rintro (⟨k,m,v⟩|v)
      · exact ⟨k,Nat.le_succ_of_le m,v⟩
      exact ⟨_,le_rfl,v⟩
    rintro ⟨k,m,v⟩
    rcases Nat.eq_or_lt_of_le m with rfl|z
    · exact .inr v
    exact .inl ⟨k,Nat.le_of_lt_succ z,v⟩

def Catalogue.rule (u : ℕ → N L) : AtomRule (inL V) where
  read n a i j f := ∃k, k ≤ 9 ∧ C.line u k n a i j f
  test := C.finite_def u 9

theorem Catalogue.supply {u : ℕ → N L} (bound : ∀ k, u (k+9) = u 9) :
    Supply (C.rule u) C.atom base u := by
  intro k n i j fin sub mi mj
  obtain ⟨f,b⟩ := R5UpperTruth.build L.H.innerCore (C.matrix k) fin (C.slots k i j)
  have w := well_build L.H.innerCore b fin (fun l => by
    rcases C.fits k i j l with a|a|a
    · rwa [a]
    · rwa [a]
    exact sub _ a)
  obtain ⟨d,p⟩ := pool L
  have row : C.line u k n (u k).val i j f := ⟨rfl,p.inside _ (p.child w).1,b⟩
  refine ⟨f,w,?_,b⟩
  by_cases z : k ≤ 9
  · exact ⟨k,z,row⟩
  obtain ⟨l,rfl⟩ : ∃l, k=l+9 := ⟨k-9,by omega⟩
  refine ⟨9,le_rfl,?_⟩
  unfold Catalogue.line at row ⊢
  rw [(C.bounded l).1,(C.bounded l).2,bound] at row
  rwa [bound]

variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop}

theorem env_bound (R : RawModel W) (d e : α) (k : ℕ) : env R d e (k+9) = env R d e 9 := by
  rw [env,if_neg (by omega),show k+9-5=k+4 by omega]
  rfl

theorem Catalogue.supply_env [LinearOrder (N L)] [_root_.Zero (N L)]
    (R : RawModel (E L)) (d e : N L) :
    Supply (C.rule (env R d e)) C.atom base (env R d e) := C.supply (env_bound R d e)

end
end R5TranslateEnd
