import R5TranslateSymbolsParts
import R5TranslateImpGraphs
import R5TranslateImpRows
import R5TranslateEnd

/-! 固定号记录方程正好刻画所有字典的重号语义相容性。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5TranslateSymbols
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateEnd R5TranslateImp
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open R5AdmissibleModel
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))

def ids (d e : N L) := symbols d e (num R Raw.fstIndex) (num R Raw.sndIndex) (num R Raw.succIndex)

theorem big (d e : N L) (k : ℕ) : env R d e (k+5) = mark R (ids R d e k) := by
  simp [env,ids]

theorem apart {i : ℕ} (hi : i<5) (x : N L) : num R i ≠ mark R x := by
  have z (y) := Ne.symm (S_ne R y)
  match i with
  | 0 | 1 | 2 | 3 | 4 => simp [num,mark,z,R.succ_injective.eq_iff]
  | _+5 => omega

theorem split {d e : N L} {i j : ℕ} (h : env R d e i = env R d e j) :
    i=j ∨ ∃ k l, i=k+5 ∧ j=l+5 ∧ ids R d e k = ids R d e l := by
  have cases' (k : ℕ) : k<5 ∨ ∃t, k=t+5 := by
    by_cases a : k<5
    · exact .inl a
    exact .inr ⟨k-5,by omega⟩
  rcases cases' i with a|⟨k,rfl⟩ <;> rcases cases' j with b|⟨l,rfl⟩
  · simp only [env,if_pos a,if_pos b] at h; exact .inl (digits R h)
  · rw [big,env,if_pos a] at h; exact (apart R a _ h).elim
  · rw [big,env,if_pos b] at h; exact (apart R b _ h.symm).elim
  exact .inr ⟨k,l,rfl,rfl,by simpa only [big,mark,R.succ_injective.eq_iff] using h⟩

def Faithful (a : ℕ) := ∀ k, Reserved k → runs a (num R k) = E L k

theorem exact_iff (a : ℕ) : Faithful R a ↔ ∀ (d e : N L) i j,
    ids R d e i = ids R d e j → tests a d e i = tests a d e j := by
  constructor
  · intro t d e i j h
    have same' (k : ℕ) : tests a d e k = runs a (ids R d e k) := by
      match k with
      | 0 | 1 => rfl
      | 2 => exact (t _ (.inl rfl)).symm
      | 3 => exact (t _ (.inr (.inl rfl))).symm
      | _+4 => exact (t _ (.inr (.inr rfl))).symm
    rw [same',same',h]
  intro b k e
  rcases e with rfl|rfl|rfl
  · exact b (num R Raw.fstIndex) R.zero 0 2 rfl
  · exact b (num R Raw.sndIndex) R.zero 0 3 rfl
  exact b (num R Raw.succIndex) R.zero 0 4 rfl

abbrev fuel := R5TruthArithmetic.fuel P

theorem faithful : Faithful R fuel := by
  intro k u
  funext x y
  apply propext
  have t := fixed_yes R u x y
  simp only [Machine.Yes,pair_eq L R] at t
  exact t

theorem program_iff : ∀ i, i = Raw.fstIndex ∨ i = Raw.sndIndex ∨ i = Raw.succIndex →
    ∀ x y : N L, runs fuel (num R i) x y ↔ E L i x y := by
  intro i m x y
  rw [faithful R i m]

theorem fst_iff (x y : N L) : runs fuel (num R Raw.fstIndex) x y ↔ E L Raw.fstIndex x y :=
  program_iff R _ (.inl rfl) x y

theorem snd_iff (x y : N L) : runs fuel (num R Raw.sndIndex) x y ↔ E L Raw.sndIndex x y :=
  program_iff R _ (.inr (.inl rfl)) x y

theorem succ_iff (x y : N L) : runs fuel (num R Raw.succIndex) x y ↔ E L Raw.succIndex x y :=
  program_iff R _ (.inr (.inr rfl)) x y

variable {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)

def Compatible (d e : N L) := ∀ i j, env R d e i = env R d e j →
  relation i = relation j ∧ args J.σ i = args J.σ j

theorem shared_compatible {a : ℕ} {d e : N L}
    (s : Shared J (tests a d e))
    (h : ∀ i j, ids R d e i = ids R d e j → tests a d e i = tests a d e j) : Compatible R J d e := by
  intro i j eq
  rcases split R eq with rfl|⟨k,l,rfl,rfl,p⟩
  · exact ⟨rfl,rfl⟩
  have w := s k l (h _ _ p)
  refine ⟨rfl,?_⟩
  funext x y v
  match v with
  | 0 | 1 | 2 => rfl
  | _+3 => exact w

theorem compatible {a : ℕ} {d e : N L} (t : Faithful R a)
    (s : Shared J (tests a d e)) : Compatible R J d e :=
  shared_compatible R J s ((exact_iff R a).mp t _ _)

theorem alias_iff {a : ℕ} {d e : N L} (g : Graphs J (tests a d e)) (s : Shared J (tests a d e)) :
    Compatible R J d e ↔ ∀ i j, ids R d e i = ids R d e j → tests a d e i = tests a d e j := by
  constructor
  · intro h i j p
    have z := (h (i+5) (j+5) (by rw [big,big,p])).2
    have eq : J.σ (port i) = J.σ (port j) := congrFun (congrFun (congrFun z J.n) J.n) 3
    have t := J.fit (port i)
    rw [eq] at t
    have b := J.len.single t (J.fit (port j))
    funext x y
    apply propext
    rw [← g,← g,b]
  exact shared_compatible R J s

end
end R5TranslateSymbols
