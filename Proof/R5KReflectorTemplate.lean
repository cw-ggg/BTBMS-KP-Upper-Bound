import R5KZeroFixed

/-! 内部长度的键、顶标及模板。模板的每个坐标须来自同一份内部数码。 -/
set_option autoImplicit false
namespace R5KReflector
open OneY.PairPTO.ACA Geo OmegaY.PTO.Sentence.Local
noncomputable section
variable {N X : Type} [LinearOrder N] [Zero N] (M : Model N) (e : N ≃ X)
  {n k : N}

abbrev I (n : N) := {i : N // i < n}
abbrev Key (k : N) (X : Type) := I k → WithTop X
abbrev Template (k n : N) := Key k (I n)

def digit (x : N) : WithTop X :=
  if h : x = 0 then ⊤ else ↑(e (Classical.choose ((split_num M x).resolve_left (Ne.symm h))))

@[simp] theorem digit_zero : digit M e 0 = ⊤ := by simp [digit]
@[simp] theorem digit_succ (x : N) : digit M e (M.S x) = ↑(e x) := by
  have h := (split_num M (M.S x)).resolve_left (Ne.symm (nz M x))
  rw [digit,dif_neg (nz M x)]
  exact congrArg (fun a => (↑(e a) : WithTop X)) (inj M (Classical.choose_spec h))

theorem digit_injective : Function.Injective (digit M e) := by
  intro a b h
  rcases split_num M a with rfl|⟨x,rfl⟩ <;> rcases split_num M b with rfl|⟨y,rfl⟩ <;>
    simp only [digit_zero,digit_succ] at h
  · rfl
  · exact (WithTop.coe_ne_top h.symm).elim
  · exact (WithTop.coe_ne_top h).elim
  · exact congrArg M.S (e.injective (WithTop.coe_injective h))

def key (k q : N) : Key k X := fun i => digit M e (M.atIndex q i.val)
def place (n f : N) : I n → X := fun i => e (M.atIndex f i.val)
def eval (t : Template k n) (f : I n → X) : Key k X := fun i => WithTop.map f (t i)
def addr (i : WithTop (I n)) : N := WithTop.recTopCoe 0 (fun j => M.S j.val) i
def Coded (t : Template k n) := ∃ d, ∀ i : I k, M.atIndex d i.val = addr M (t i)

def Carry (n f g p q : N) := (0 = p ∧ 0 = q) ∨
  ∃ a, a < n ∧ M.S (M.atIndex f a) = p ∧ M.S (M.atIndex g a) = q

def Match (n f g p q i d : N) :=
  (0 = d ∧ 0 = M.atIndex p i ∧ 0 = M.atIndex q i) ∨
  ∃ a, a < n ∧ M.S a = d ∧ M.S (M.atIndex f a) = M.atIndex p i ∧
    M.S (M.atIndex g a) = M.atIndex q i

theorem match_def (n f g p q : N) : Bin M (Match M n f g p q) := by
  intro i d hi hd
  have a := (M.K p).idx hi
  have b := (M.K q).idx hi
  have u := ((M.K 0).eq hd).and (((M.K 0).eq a).and ((M.K 0).eq b))
  have v := M.ex (p := fun j x => x < n ∧ M.S x = d j ∧
      M.S (M.atIndex f x) = M.atIndex p (i j) ∧ M.S (M.atIndex g x) = M.atIndex q (i j))
    (fun hj hx => (hx.lt (M.K n)).and ((hx.succ.eq (hd.comp hj)).and
      ((((M.K f).idx hx).succ.eq (a.comp hj)).and (((M.K g).idx hx).succ.eq (b.comp hj)))))
  exact (u.neg.imp v).of_eq (fun _ => by simp [Match,imp_iff_or_not,or_comm])

/-- 逐位的存在量词通过内部最小选择及收集合成一个模板数码。 -/
theorem template_of_move (k n f g p q : N)
    (h : ∀ i, i < k → Carry M n f g (M.atIndex p i) (M.atIndex q i)) :
    ∃ t : Template k n, Coded M t ∧ key M e k p = eval t (place M e n f) ∧
      key M e k q = eval t (place M e n g) := by
  let r := fun i d => i < k → Match M n f g p q i d
  have b : Bin M r := fun hi hd => (hi.lt (M.K k)).imp (match_def M n f g p q hi hd)
  have tot (i : N) : ∃ d, r i d := by
    by_cases a : i < k
    · rcases h i a with z|⟨x,l,u,v⟩
      · exact ⟨0,fun _ => .inl ⟨rfl,z⟩⟩
      · exact ⟨M.S x,fun _ => .inr ⟨x,l,rfl,u,v⟩⟩
    exact ⟨0,fun u => (a u).elim⟩
  obtain ⟨s,hs,ok⟩ := M.pick b tot
  obtain ⟨d,hd⟩ := M.collect hs k
  have one (i : I k) : ∃ j : WithTop (I n), M.atIndex d i.val = addr M j ∧
      key M e k p i = WithTop.map (place M e n f) j ∧
      key M e k q i = WithTop.map (place M e n g) j := by
    rw [hd _ i.property]
    rcases ok _ i.property with ⟨z,u,v⟩|⟨x,l,z,u,v⟩
    · exact ⟨⊤,z.symm,by simp [key,← u],by simp [key,← v]⟩
    · exact ⟨↑(⟨x,l⟩ : I n),z.symm,by simp [key,place,← u],by simp [key,place,← v]⟩
  choose t ht using one
  exact ⟨t,⟨d,fun i => (ht i).1⟩,funext fun i => (ht i).2.1,funext fun i => (ht i).2.2⟩

theorem move_of_template {t : Template k n} {f g p q : N}
    (u : key M e k p = eval t (place M e n f)) (v : key M e k q = eval t (place M e n g)) :
    ∀ i, i < k → Carry M n f g (M.atIndex p i) (M.atIndex q i) := by
  intro i l
  have a := congrFun u ⟨i,l⟩
  have b := congrFun v ⟨i,l⟩
  unfold key eval at a b
  generalize t ⟨i,l⟩ = w at a b
  cases w using WithTop.recTopCoe with
  | top => exact .inl ⟨digit_injective M e ((digit_zero M e).trans a.symm),
      digit_injective M e ((digit_zero M e).trans b.symm)⟩
  | coe j => exact .inr ⟨j.val,j.property,digit_injective M e ((digit_succ M e _).trans a.symm),
      digit_injective M e ((digit_succ M e _).trans b.symm)⟩

variable [LinearOrder X]

def Earlier (p q : Key k X) := ∃ i, p i < q i ∧ ∀ j, j < i → p j = q j
def Fits (p : Key k X) (x : X) := Monotone p ∧ ∀ i, p i = ⊤ ∨ p i ≤ ↑x

omit [Zero N] in
theorem fits_eval {f : I n → X} (hf : StrictMono f) (t : Template k n) (x : I n) :
    Fits (eval t f) (f x) ↔ Fits t x := by
  have same (i j : WithTop (I n)) : WithTop.map f i ≤ WithTop.map f j ↔ i ≤ j := by
    cases i using WithTop.recTopCoe <;> cases j using WithTop.recTopCoe <;>
      simp [hf.le_iff_le]
  have bound (i : WithTop (I n)) : (WithTop.map f i = ⊤ ∨ WithTop.map f i ≤ ↑(f x)) ↔
      i = ⊤ ∨ i ≤ ↑x := by
    cases i using WithTop.recTopCoe <;> simp [hf.le_iff_le]
  simp only [Fits,Monotone,eval,same,bound]

end
end R5KReflector
