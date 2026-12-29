import R5KFairParametersCollect

/-! Actual formulas with output register 1. A word alternates registers 1
and 5 under bounded quantifiers. Slot 4 is local to each pair test. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairParameters
open R5KFairCompile Function R5KLogic R5KLowerGap
open R5KFairFamilies (Ready single single_mat single_fresh withOmega)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
variable {w : World} {τ : ℕ → Obj} {p q : Formula} {i j t : ℕ}

def duo (i j t : ℕ) := ((bel i j).and (bel t j)).and
  (every 4 j ((Formula.eq 4 i).neg.imp (.eq 4 t)))

theorem duo_mat (h : j ≠ 4) : Matrix true (duo i j t) :=
  .both (.both (.mem _ _) (.mem _ _)) (every_small h.symm
    (.neg (.both (.neg (.eq _ _)) (.neg (.eq _ _)))))

theorem duo_free (a : i ≠ 3) (b : j ≠ 3) (c : t ≠ 3) : ¬(duo i j t).free false 3 := by
  simp [duo,bel,every,bounded,Formula.free,Formula.imp,a.symm,b.symm,c.symm]

theorem duo_iff (σ : ℕ → Obj) (a : i ≠ 4) (b : j ≠ 4) (c : t ≠ 4) :
    Sat σ (duo i j t) ↔ σ j = wrap (some (σ t)) (σ i) := by
  simp only [Sat,duo,every_real b.symm,bel,Formula.real_imp,Formula.Real,
    update_self,update_of_ne a,update_of_ne c,Reduct.Mem,rel]
  constructor
  · rintro ⟨⟨l,r⟩,h⟩
    apply extensional; intro x; rw [wrap_mem,Option.some.injEq]
    constructor
    · intro m; exact or_iff_not_imp_left.mpr fun e => (h x m e).symm
    rintro (e|e) <;> grind
  intro h
  simp only [h,wrap_mem,Option.some.injEq]
  grind

theorem cover_path (h : ∀ {w : World} {σ}, Ready w σ → ∃ r : Lane, Active w r ∧
    ∀ {v f n}, Keep w v n f → ∀ x y, Holds p (shift f ∘ σ) x y → y = path (liftPath f r) x) :
    Covered p := by
  intro w σ a
  obtain ⟨r,b,g⟩ := h a
  obtain ⟨z,c,e⟩ := family (a 2) b
  refine ⟨_,c,?_⟩
  intro v f n j x m y d
  exact ((e.move j (a 2) c b) y).mpr ⟨_,(stable j (down (a 2) m) (a 2)).mpr m,(g j _ _ d).symm⟩

theorem cover_duo (u : t ≠ 0) (v : t ≠ 1) (r : t ≠ 4) : Covered (duo 0 1 t) := by
  apply cover_path
  intro w σ a
  refine ⟨[some (σ t)],?_,?_⟩
  · simpa [Active] using a t
  intro _ _ _ _ x y h
  rw [Holds,duo_iff _ (by decide) (by decide) r,update_self,update_of_ne v,
    update_of_ne u,update_of_ne (by decide : (0:ℕ) ≠ 1),update_self] at h
  exact h

theorem cover_single : Covered single := by
  apply cover_path
  intro w σ a
  refine ⟨[none],by simp [Active],?_⟩
  intro _ _ _ _ x y h
  simp (disch := decide) only [Holds,Sat,single,every_real,bel,Formula.Real,update_self,update_of_ne] at h
  apply extensional; intro z
  change member z y ↔ member z (wrap none x)
  simp only [wrap_mem,reduceCtorEq,or_false]
  exact ⟨h.2 z,fun e => e.symm ▸ h.1⟩

def target (k j : ℕ) := if k = 0 then j else k+5

def letter (σ : ℕ → Obj) (k : ℕ) := if k = 0 then none else some (σ (k+5))

def word (σ : ℕ → Obj) (l : List ℕ) := l.map (letter σ)

noncomputable def nested : List ℕ → ℕ → ℕ → Formula
  | [], i, _ => .eq i 0
  | k::l, i, j => bounded j i ((duo j i (target k j)).and (nested l j i))

def Reg (i j : ℕ) := i = 1 ∧ j = 5 ∨ i = 5 ∧ j = 1

theorem nested_small (l : List ℕ) (r : Reg i j) :
    Matrix true (nested l i j) ∧ ¬(nested l i j).free false 3 := by
  unfold Reg at r
  induction l generalizing i j with
  | nil => rw [nested]; exact ⟨.eq _ _,by simp [Formula.free]; omega⟩
  | cons k l ih =>
    obtain ⟨m,h⟩ := ih (i := j) (j := i) (by omega)
    have e := duo_free (i := j) (j := i) (t := target k j) (by omega) (by omega)
      (by unfold target; split <;> omega)
    rw [nested]
    refine ⟨.bd _ _ (by omega) (.both (duo_mat (by omega)) m),?_⟩
    simp [bounded,Formula.free,bel,h,e]; omega

theorem word_update (σ : ℕ → Obj) (l : List ℕ) {i : ℕ} (h : i ≤ 5) (x : Obj) :
    word (update σ i x) l = word σ l := by
  apply List.map_congr_left; intro k _
  by_cases e : k = 0
  · simp [letter,e]
  simp [letter,e,update_of_ne (show k+5 ≠ i by omega)]

theorem letter_wrap (σ : ℕ → Obj) (k : ℕ) (h : j ≤ 5) (x : Obj) :
    wrap (some (update σ j x (target k j))) x = wrap (letter σ k) x := by
  by_cases e : k = 0
  · simp [target,letter,e,wrap]
  simp [target,letter,e,update_of_ne (show k+5 ≠ j by omega)]

theorem nested_iff (σ : ℕ → Obj) (l : List ℕ) (r : Reg i j) :
    Sat σ (nested l i j) ↔ σ i = path (word σ l) (σ 0) := by
  unfold Reg at r
  induction l generalizing σ i j with
  | nil => rfl
  | cons k l ih =>
    have e (x : Obj) := ih (update σ j x) (i := j) (j := i) (by omega)
    have d (x : Obj) := duo_iff (update σ j x) (i := j) (j := i) (t := target k j)
      (by omega) (by omega) (by unfold target; split <;> omega)
    rw [nested]
    change (∃ x, member (update σ j x j) (update σ j x i) ∧
      Sat (update σ j x) (duo j i (target k j)) ∧ Sat (update σ j x) (nested l j i)) ↔ _
    simp only [d,e,update_self,update_of_ne (show i ≠ j by omega),
      update_of_ne (show 0 ≠ j by omega),word_update _ _ (show j ≤ 5 by omega),
      letter_wrap _ _ (show j ≤ 5 by omega)]
    change _ ↔ σ i = wrap (letter σ k) (path (word σ l) (σ 0))
    constructor
    · rintro ⟨x,_,a,rfl⟩; exact a
    intro a
    exact ⟨_,by rw [a,wrap_mem]; exact .inl rfl,a,rfl⟩

theorem cover_word (l : List ℕ) : Covered (nested l 1 5) := by
  apply cover_path
  intro w σ a
  refine ⟨word σ l,?_,?_⟩
  · intro x m
    obtain ⟨k,_,e⟩ := List.mem_map.mp m
    unfold letter at e; split at e
    · contradiction
    rw [← Option.some.inj e]; exact a _
  intro _ f _ _ x y h
  have e : liftPath f (word σ l) = word (shift f ∘ σ) l := by
    rw [liftPath,word,word,List.map_map]
    apply List.map_congr_left; intro k _
    unfold comp letter; split <;> rfl
  rw [Holds,nested_iff _ _ (by unfold Reg; omega : Reg 1 5),update_self,word_update _ _ (by decide),
    word_update _ _ (by decide),update_of_ne (by decide : (0:ℕ) ≠ 1),update_self] at h
  rwa [e]

theorem Covered.restrict (h : Covered p) (r : ∀ σ x y, Holds q σ x y → Holds p σ x y) : Covered q := by
  intro w σ a
  obtain ⟨z,u,b⟩ := h a
  exact ⟨_,u,fun j x m y d => b j x m y (r _ _ _ d)⟩

theorem Covered.and (h : Covered p) (q : Formula) : Covered (p.and q) :=
  h.restrict (q := p.and q) fun _ _ _ e => e.1

theorem Covered.or (h : Covered p) (r : Covered q) : Covered (p.neg.imp q) := by
  intro w σ a
  obtain ⟨s,u,b⟩ := h a
  obtain ⟨t,v,c⟩ := r a
  obtain ⟨z,j,e⟩ := represent (w := w) ((columns s).union (columns t)) (fun _ m =>
    m.elim (down u) (down v))
  refine ⟨z,j,?_⟩
  intro _ f _ k x m y d
  rw [Holds,Sat,Formula.real_imp,Formula.Real] at d
  rcases or_iff_not_imp_left.mpr d with d|d
  · obtain ⟨t',l,rfl⟩ := back k u (b k x m y d)
    exact (stable k (down u l) j).mpr ((e _).mpr (.inl l))
  obtain ⟨t',l,rfl⟩ := back k v (c k x m y d)
  exact (stable k (down v l) j).mpr ((e _).mpr (.inr l))

theorem cover_member (h : i ≠ 1) : Covered (bel 1 i) := by
  intro w σ a
  by_cases e : i = 0
  · subst i
    obtain ⟨z,j,b⟩ := unionSet (a 2)
    refine ⟨z,j,?_⟩
    intro _ _ _ k x m y d
    simp only [Holds,Sat,bel,Formula.Real,update_self,update_of_ne (show (0:ℕ) ≠ 1 by decide)] at d
    obtain ⟨y,r,rfl⟩ := back k (down (a 2) m) d
    exact (stable k (down (down (a 2) m) r) j).mpr ((b _).mpr ⟨_,m,r⟩)
  refine ⟨_,a i,?_⟩
  intro _ _ _ _ x _ y d
  simp only [Holds,Sat,bel,Formula.Real,update_self,update_of_ne h,update_of_ne e] at d
  exact d


theorem nested_holds (σ : ℕ → Obj) (l : List ℕ) (x y : Obj) :
    Holds (nested l 1 5) σ x y ↔ y = path (word σ l) x := by
  rw [Holds,nested_iff _ _ (by unfold Reg; omega : Reg 1 5),update_self,word_update _ _ (by decide),
    word_update _ _ (by decide),update_of_ne (by decide : (0:ℕ) ≠ 1),update_self]

theorem path_num (p : Lane) (i : ℕ) : path p (num i) = tower p i := by
  induction p with
  | nil => rfl
  | cons c p ih => rw [path,tower,ih]

theorem distinguish {l m : List ℕ}
    (h : ∀ x y, Holds (nested l 1 5) num x y ↔ Holds (nested m 1 5) num x y) : l = m := by
  have inj : Injective (letter num) := by
    intro i j e
    unfold letter at e
    split at e <;> split at e <;> simp_all only [Option.some.injEq,reduceCtorEq,num_inj.eq_iff]
    omega
  obtain ⟨i,r⟩ := (disjoint_tail (word num l) (word num m)).exists
  have e := (h (num i) (tower (word num l) i)).mp ((nested_holds ..).mpr (path_num _ _).symm)
  rw [nested_holds,path_num] at e
  exact List.map_injective_iff.mpr inj (r i e).1

theorem word_infinite : (Set.range (fun l => nested l 1 5)).Infinite := by
  apply Set.infinite_range_of_injective
  intro l m e
  change nested l 1 5 = nested m 1 5 at e
  apply distinguish; intro x y; rw [e]

end R5KFairParameters
