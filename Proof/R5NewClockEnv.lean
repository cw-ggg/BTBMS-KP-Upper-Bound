import R5NewClockMaps

/-! 二类内部赋值。两个坐标都是定义在全体内部自然数上的集合图。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D} {K : Space D}
    {a b g x y : Obj D} {B F : Bool → Obj D}

structure Pool (W : Scope D) (B F : Bool → Obj D) : Prop where
  nums : Numerical W
  base : ∀ b, W.has (B b)
  maps : ∀ b, Functions W (omegaObj D) (B b) (F b)

theorem pool (s : Prepared W 1 K) (u : ∀ b, W.has (B b)) : ∃ F, Pool W B F := by
  choose F f using fun b => functions s (u b)
  exact ⟨_,s.numbers,u,f⟩

namespace Pool

def domain (F : Bool → Obj D) := product (F false) (F true)

def look (F : Bool → Obj D) (b : Bool) (z i y : Obj D) :=
  ∃ h, mem h (F false) ∧ ∃ k, mem k (F true) ∧ z = pair h k ∧ At (if b then k else h) i y

theorem look_pair {h k : Obj D} (p : mem h (F false)) (q : mem k (F true)) (b : Bool) :
    look F b (pair h k) x y ↔ At (if b then k else h) x y := by
  refine ⟨?_,fun t => ⟨_,p,_,q,rfl,t⟩⟩
  rintro ⟨h',_,k',_,e,t⟩
  obtain ⟨rfl,rfl⟩ := pair_injective e
  exact t

variable (P : Pool W B F)
include P

theorem has : W.has (domain F) := Scope.product (P.maps false).1 (P.maps true).1

theorem exists_env (e : ∀ b, ∃ y, mem y (B b)) : ∃ z, mem z (domain F) := by
  have f (b) : ∃ y, mem y (F b) := by
    obtain ⟨y,k⟩ := e b
    obtain ⟨z,h,t⟩ := constant P.nums.omega (P.base b) k
    exact ⟨z,((P.maps b).2 _).mpr ⟨h,t⟩⟩
  obtain ⟨x,u⟩ := f false
  obtain ⟨y,v⟩ := f true
  exact ⟨_,(pair_mem_product _ _ _ _).mpr ⟨u,v⟩⟩

theorem plain (b : Bool) : LocalRow W (look F b) := by
  intro X τ z i y u v w
  refine Plain.existsPart false (Mark.const (P.maps false).1) ?_
  intro Y υ π m h k
  refine Plain.existsPart false (Mark.const (P.maps true).1) ?_
  intro Z κ σ n g l
  let t := m.trans n
  have a : Mark W κ (fun z => if b then g z else h (σ z)) := by
    cases b
    · exact n.pull k
    exact l
  exact (Plain.pair (t.pull u) (n.pull k) l).and (Plain.entry a (t.pull v) (t.pull w))

theorem total (p : mem g (domain F)) (b : Bool) (m : Here x) :
    ∃ y, mem y (B b) ∧ look F b g x y := by
  obtain ⟨h,k,u,v,rfl⟩ := (mem_product _ _ _).mp p
  have r : mem (if b then k else h) (F b) := by cases b <;> assumption
  obtain ⟨y,j,q⟩ := (((P.maps b).2 _).mp r).2.2.2 _ m
  exact ⟨_,j,(look_pair u v b).mpr q⟩

theorem unique (p : mem g (domain F)) {b : Bool} {z : Obj D} (u : look F b g x y)
    (v : look F b g x z) : y=z := by
  obtain ⟨h,k,j,l,rfl⟩ := (mem_product _ _ _).mp p
  have r : mem (if b then k else h) (F b) := by cases b <;> assumption
  have f := (((P.maps b).2 _).mp r).2
  have e := (look_pair j l b).mp u
  have t := (look_pair j l b).mp v
  exact f.2.1 _ (f.1.read e).1 _ (f.1.read e).2 _ (f.1.read t).2 e t

def change (B F : Bool → Obj D) : Update D := fun b x g h =>
  ∀ c i, Here i → ¬(b=c ∧ x=i) → ∀ y, mem y (B c) → (look F c g i y ↔ look F c h i y)

theorem change_plain (b : Bool) : LocalRow W (change B F b) := by
  intro X τ x g h u v w
  let Q := fun z c => ∀ i, Here i → ¬(b=c ∧ x z=i) → ∀ y, mem y (B c) →
    (look F c (g z) i y ↔ look F c (h z) i y)
  have d (c) : Plain W τ (fun z => Q z c) := by
    refine Plain.forallPart false (Mark.const P.nums.omega) ?_
    intro Y υ π m i k
    have l : Plain W υ (fun z => b=c ∧ x (π z)=i z) := by
      by_cases e : b=c
      · exact (Plain.eq (m.pull u) k).congr fun _ => (and_iff_right e).symm
      exact ((Plain.eq k k).neg).congr fun _ => by simp [e]
    refine l.neg.imp (Plain.forallPart false (Mark.const (P.base c)) ?_)
    intro Z κ σ n y t
    exact (P.plain c ((m.trans n).pull v) (n.pull k) t).iff
      (P.plain c ((m.trans n).pull w) (n.pull k) t)
  exact ((d false).and (d true)).congr fun _ =>
    ⟨fun j c => by cases c; exact j.1; exact j.2,fun j => ⟨j false,j true⟩⟩

theorem write (p : mem g (domain F)) {b : Bool} (m : Here x) (n : mem y (B b)) :
    ∃ z, mem z (domain F) ∧ change B F b x g z ∧ look F b z x y := by
  obtain ⟨h,k,j,l,rfl⟩ := (mem_product _ _ _).mp p
  have r : mem (if b then k else h) (F b) := by cases b <;> assumption
  obtain ⟨t,e⟩ := ((P.maps b).2 _).mp r
  obtain ⟨z,a,v,q,f⟩ := patch P.nums.omega (P.base b) m n t e
  have o := ((P.maps b).2 _).mpr ⟨a,v⟩
  cases b with
  | false =>
    refine ⟨_,(pair_mem_product _ _ _ _).mpr ⟨o,l⟩,?_,(look_pair o l false).mpr q⟩
    intro c i _ d u _
    rw [look_pair j l,look_pair o l]
    cases c
    · exact (f i u fun t => d ⟨rfl,t.symm⟩).symm
    rfl
  | true =>
    refine ⟨_,(pair_mem_product _ _ _ _).mpr ⟨j,o⟩,?_,(look_pair j o true).mpr q⟩
    intro c i _ d u _
    rw [look_pair j l,look_pair j o]
    cases c
    · rfl
    exact (f i u fun t => d ⟨rfl,t.symm⟩).symm

theorem parallel {b c : Bool} {i h z : Obj D}
    (q : mem h (domain F)) (v : mem z (domain F))
    (n : Here i)
    (r : change B F b x g h) (s : change B F c i g z) :
    ∃ w, mem w (domain F) ∧ change B F c i h w ∧ change B F b x z w := by
  obtain ⟨y,l,t⟩ := P.total v c n
  obtain ⟨w,o,u,a⟩ := P.write q n l
  refine ⟨w,o,u,?_⟩
  intro d j e h' y f
  by_cases g : c=d ∧ i=j
  · obtain ⟨rfl,rfl⟩ := g
    exact ⟨fun b => (P.unique v t b) ▸ a,fun b => (P.unique o a b) ▸ t⟩
  exact (s _ _ e g _ f).symm.trans ((r _ _ e h' _ f).trans (u _ _ e g _ f))

theorem slots : Slots (domain F) (change B F) := by
  constructor
  · intro b x y w _ _ t z _
    constructor
    · intro r c i e d u m
      exact (t c i e d u m).symm.trans (r c i e d u m)
    intro r c i e d u m
    exact (t c i e d u m).trans (r c i e d u m)
  intro b x c r _ y w m n t
  constructor
  · exact fun _ j l => P.parallel n j (nat_mem D r) t l
  intro z j l
  obtain ⟨o,h,u,v⟩ := P.parallel m j (nat_mem D r)
    (show change B F b (natObj D x) w y from fun e i p d a f => (t e i p d a f).symm) l
  exact ⟨o,h,u,fun e i p d a f => (v e i p d a f).symm⟩

end Pool
end R5NewClock.Proof
