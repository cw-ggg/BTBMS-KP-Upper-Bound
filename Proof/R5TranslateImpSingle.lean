import R5TranslateImpCatalogue
import R5TranslateRowsLayout

/-! 当且仅讨论同号功能性时，另要求相应的三个固定程序规格。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5TranslateImp
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5TranslateEnd
open R5TranslatePool (Diagram Single build_single)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
  {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)
  [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
  {k : ℕ} {d e : N L}

def Correct (k : ℕ) := ∀ i, i = Raw.fstIndex ∨ i = Raw.sndIndex ∨ i = Raw.succIndex →
  ∀ x y : N L, runs k (num R i) x y ↔ E L i x y

def prog (d e : N L) := symbols d e (num R Raw.fstIndex) (num R Raw.sndIndex) (num R Raw.succIndex)

theorem by_number (correct : Correct R k) (i : ℕ) :
    tests k d e i = runs k (prog R d e i) := by
  have eq (j) (u : j=Raw.fstIndex ∨ j=Raw.sndIndex ∨ j=Raw.succIndex) :
      E L j = runs k (num R j) := funext fun x => funext fun y => propext (correct j u x y).symm
  match i with
  | 0 | 1 => rfl
  | 2 => exact eq _ (.inl rfl)
  | 3 => exact eq _ (.inr (.inl rfl))
  | _+4 => exact eq _ (.inr (.inr rfl))

theorem small_ne {i : ℕ} (h : i < 5) (x : N L) : num R i ≠ mark R x := by
  have no (z) := (S_ne R z).symm
  have l : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases l with rfl|rfl|rfl|rfl|rfl <;> simp [num,mark,R.succ_injective.eq_iff,no]

theorem program_tag (i : ℕ) : env R d e (i+5) = mark R (prog R d e i) := by
  simp [env,prog]

theorem same_atom (correct : Correct R k) (sh : Shared J (tests k d e))
    {a b : ℕ} (eq : env R d e a = env R d e b) :
    relation a = relation b ∧ args J.σ a = args J.σ b := by
  by_cases h : a < 5
  · rw [env,if_pos h] at eq
    by_cases l : b < 5
    · rw [env,if_pos l] at eq
      rw [digits R eq]; exact ⟨rfl,rfl⟩
    rw [env,if_neg l] at eq
    exact (small_ne R h _ eq).elim
  by_cases l : b < 5
  · rw [env,if_neg h,env,if_pos l] at eq
    exact (small_ne R l _ eq.symm).elim
  obtain ⟨i,rfl⟩ : ∃i, a=i+5 := ⟨a-5,by omega⟩
  obtain ⟨j,rfl⟩ : ∃j, b=j+5 := ⟨b-5,by omega⟩
  rw [program_tag,program_tag] at eq
  simp only [mark,R.succ_injective.eq_iff] at eq
  have s := sh i j (by rw [by_number R correct,by_number R correct,eq])
  refine ⟨rfl,?_⟩
  funext x y t
  match t with
  | 0 | 1 | 2 => rfl
  | _+3 => exact s

theorem single (correct : Correct R k) (sh : Shared J (tests k d e)) :
    Single ((catalogue J).rule (env R d e)) := by
  rintro n a i j f g ⟨p,_,rfl,_,u⟩ ⟨q,_,eq,_,v⟩
  obtain ⟨r,s⟩ := same_atom J R correct sh (a:=p) (b:=q) (Subtype.ext eq)
  change R5UpperTruth.Build _ n (args J.σ p i j) (relation p) f at u
  rw [r,s] at u
  exact build_single L.H.innerCore u v

theorem decoder (correct : Correct R k) (sh : Shared J (tests k d e))
    (Q : Diagram R ((catalogue J).rule (env R d e))) {T : Obj V} (r : Q.Reads T) :
    R5TranslateRows.Decoder R Q.d T Q.I := by
  apply R5TranslateRows.Decoder.of_layout Q.layout r (fun h => h.1)
  intro _ _ _ _ _ a b
  obtain ⟨_,s⟩ := a.1
  exact Q.unique (single J R correct sh) s a b

end
end R5TranslateImp
