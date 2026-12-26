import R5TranslatePoolBase

/-! 自然数槽图取自同一 L.c。改槽用 M 自身的有界分离，保留另一类的整张图。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5TranslatePool
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef Parse
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}

def Total (T : Relation U) (w n A : U) := ∀i, Mem T i w →
  ∃x, Mem T x n ∧ Graph.Entry T A i x ∧ ∀y, Mem T y w → Graph.Entry T A i y → y=x

def Swap (T : Relation U) (w A i n B : U) := ∀j, Mem T j w → ∀y, Mem T y w →
  (Graph.Entry T B j y ↔ (j=i ∧ y=n) ∨ (j≠i ∧ Graph.Entry T A j y))

structure Codes (L : Layer V) (n A : Obj V) (τ : N L → Obj V) : Prop where
  mem : Mem (inL V) A L.c
  slot : ∀ i, Mem (inL V) (τ i) n
  entry : ∀i y, Mem (inL V) y L.H.natural → (Graph.Entry (inL V) A i.val y ↔ y=τ i)

structure Maps (L : Layer V) (n A B : Obj V) (σ : Env L) : Prop where
  fin : FiniteOrd (inL V) n
  fst : Codes L n A (σ false)
  snd : Codes L n B (σ true)

variable {n m A B C : Obj V} {τ : N L → Obj V} {σ : Env L}

theorem small (L : Layer V) {n y : Obj V} (h : FiniteOrd (inL V) n) (u : Mem (inL V) y n) :
    Mem (inL V) y L.H.natural := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  exact L.H.innerCore.ord.1 _ (h _ L.H.same_numbers.1) _ u

theorem Codes.get (a : Codes L n A τ) (h : FiniteOrd (inL V) n) (i : N L) :
    Graph.Entry (inL V) A i.val (τ i) :=
  (a.entry i _ (small L h (a.slot i))).mpr rfl

theorem Codes.total (a : Codes L n A τ) (h : FiniteOrd (inL V) n) :
    Total (inL V) L.H.natural n A := by
  intro i u
  let j : N L := ⟨i,u⟩
  exact ⟨_,a.slot j,a.get h j,fun y v => (a.entry j y v).mp⟩

theorem recover (L : Layer V) (u : Mem (inL V) A L.c) (a : Total (inL V) L.H.natural n A) :
    ∃τ, Codes L n A τ := by
  choose τ v e l using fun j : N L => a j.val j.property
  exact ⟨τ,u,v,fun i y k => ⟨l i y k,by rintro rfl; exact e i⟩⟩

theorem Maps.slot (a : Maps L n A B σ) : ∀s i, Mem (inL V) (σ s i) n := by
  rintro (_|_)
  · exact a.fst.slot
  exact a.snd.slot

theorem Maps.constant (L : Layer V) (h : FiniteOrd (inL V) n) {v : Obj V}
    (u : Mem (inL V) v n) : ∃A, Maps L n A A (fun _ _ => v) := by
  letI : Nonempty L.M := ⟨L.numObj⟩
  let x : L.M := ⟨v,L.trans _ L.numObj.property _ (small L h u)⟩
  obtain ⟨g,e⟩ := L.model.relation L.numObj L.numObj (R:=fun _ y => y=x)
    (D1.bounded (by kp_form))
  suffices a : Codes L n g.val (fun _ => v) from ⟨_,h,a,a⟩
  refine ⟨g.property,fun _ => u,?_⟩
  intro i y my
  let j : L.M := ⟨i.val,L.trans _ L.numObj.property _ i.property⟩
  let z : L.M := ⟨y,L.trans _ L.numObj.property _ my⟩
  let p := L.H.innerCore.passage L.trans L.numObj.property
  exact (p.entry g j z).symm.trans ((e j z).trans ((and_iff_right
    (show Mem (inner (inL V) L.c) j L.numObj from i.property)).trans
    ((and_iff_right (show Mem (inner (inL V) L.c) z L.numObj from my)).trans Subtype.val_inj.symm)))

theorem swap (L : Layer V) (u : Mem (inL V) A L.c) (i : N L) (h : FiniteOrd (inL V) n) :
    ∃B, Mem (inL V) B L.c ∧ Swap (inL V) L.H.natural A i.val n B := by
  letI : Nonempty L.M := ⟨L.numObj⟩
  let x : L.M := ⟨i.val,L.trans _ L.numObj.property _ i.property⟩
  let t : L.M := ⟨n,L.trans _ L.numObj.property _ (h _ L.H.same_numbers.1)⟩
  let a : L.M := ⟨A,u⟩
  obtain ⟨g,e⟩ := L.model.relation L.numObj L.numObj
    (R:=fun j y => (j=x ∧ y=t) ∨ (j≠x ∧ Graph.Entry (inner (inL V) L.c) a j y))
    (D1.bounded (by kp_form))
  refine ⟨_,g.property,?_⟩
  intro j mj y my
  let b : L.M := ⟨j,L.trans _ L.numObj.property _ mj⟩
  let z : L.M := ⟨y,L.trans _ L.numObj.property _ my⟩
  let p := L.H.innerCore.passage L.trans L.numObj.property
  refine (p.entry g b z).symm.trans ((e b z).trans ?_)
  have q : b=x ↔ j=i.val := Subtype.val_inj.symm
  have r : z=t ↔ y=n := Subtype.val_inj.symm
  exact (and_iff_right (show Mem (inner (inL V) L.c) b L.numObj from mj)).trans
    ((and_iff_right (show Mem (inner (inL V) L.c) z L.numObj from my)).trans
      (or_congr (and_congr q r) (and_congr (not_congr q) (p.entry a b z))))


theorem Codes.grow (a : Codes L n A τ) (s : Check.Succ (inL V) n m) : Codes L m A τ :=
  ⟨a.mem,fun i => (s _).mpr (.inl (a.slot i)),a.entry⟩

variable [LinearOrder (N L)]

theorem Codes.change (a : Codes L n A τ) (s : Check.Succ (inL V) n m)
    (i : N L) (v : Mem (inL V) C L.c) (b : Swap (inL V) L.H.natural A i.val n C) :
    Codes L m C (fun j => if j=i then n else τ j) := by
  refine ⟨v,?_,?_⟩
  · intro j
    split
    · exact (s _).mpr (.inr rfl)
    exact (a.grow s).slot j
  intro j y u
  rw [b j.val j.property y u, a.entry j y u, Subtype.val_inj]
  by_cases q : j=i <;> simp [q,Subtype.val_inj]


theorem Maps.change (a : Maps L n A B σ) (h : Check.Succ (inL V) n m)
    (b : Bool) (i : N L) (v : Mem (inL V) C L.c)
    (e : Swap (inL V) L.H.natural (if b then B else A) i.val n C) :
    Maps L m (if b then A else C) (if b then C else B) (push σ b i n) := by
  obtain ⟨k,p,l⟩ := Truth.kp_finite_succ L.H.innerCore a.fin
  obtain rfl : k=m := L.H.innerCore.ext _ _ fun j => (p j).trans (h j).symm
  unfold push
  cases b
  · refine ⟨l,?_,?_⟩
    · simpa using a.fst.change h i v e
    simpa using a.snd.grow h
  refine ⟨l,?_,?_⟩
  · simpa using a.fst.grow h
  simpa using a.snd.change h i v e

end
end R5TranslatePool
