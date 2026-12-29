import R5KFairEnlargeMove
import R5KFairOrdinalGrid
set_option autoImplicit false
noncomputable section
namespace R5KFairEnlarge
open Function R5KFairCompile R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairRegular (Columns)
open R5KFairFamilies (Ready)
open R5KLowerRestart.FairRun (X)

open R5KFairParameters.Conflict (request request_read RowOf)
open R5KFairRegular (matrix collect_mat)
open R5KFairRegular (some_name)
open R5KFairParameters.Conflict (ordered ordered_mat ordered_read GoodSlot)
open R5KLowerRestart.FairRun (graph)

open R5KFairOrdinal (Z img img_mem grid grid_small grid_fresh grid_source)

def Uniform (t : Z → Z) := ∀ f, ObjF f → ObjF (t ∘ f)

theorem Uniform.image {t : Z → Z} (h : Uniform t) (u : U) :
    ∃ z, ∀ y, Mem V y z ↔ ∃ x, Mem V x u ∧ t (dec x) = dec y := by
  have a : Fine (img t (dec u)) := ObjF.image (decode u) (fun _ => t) (fun _ _ => h)
  refine ⟨code a,fun y => ?_⟩
  rw [Mem,V,dec_code,img_mem]
  constructor
  · rintro ⟨x,m,e⟩; obtain ⟨i,rfl⟩ := down m; exact ⟨_,m,e⟩
  rintro ⟨x,m,e⟩; exact ⟨_,m,e⟩

theorem Uniform.atCode {t : Z → Z} (h : Uniform t) (x : U) : Fine (t (dec x)) := h _ (decode x)

def row (a x : Z) := img (ZFSet.pair x) a

theorem uniform_row (a : U) : Uniform (row (dec a)) := by
  intro f j
  apply ObjF.image (decode a) (fun s => ZFSet.pair (f s))
  exact fun r e u k => (j.ren e).pair k

theorem rows (a b : U) : ∃ z, ∀ x, Mem V x a → ∃ y, Mem V y z ∧
    ∀ j, Graph.Entry V y x j ↔ Mem V j b := by
  obtain ⟨z,r⟩ := (uniform_row b).image a
  refine ⟨z,fun x m => ⟨code ((uniform_row b).atCode x),(r _).mpr ⟨x,m,(dec_code _).symm⟩,?_⟩⟩
  intro j; rw [entry_iff,dec_code,row,img_mem]
  exact ⟨fun ⟨i,v,e⟩ => by rw [(ZFSet.pair_injective e).2] at v; exact v,fun v => ⟨_,v,rfl⟩⟩

theorem square (a b : U) : ∃ z, ∀ x j, Mem V x a → Mem V j b → Graph.Entry V z x j := by
  obtain ⟨z,r⟩ := rows a b; obtain ⟨u,h⟩ := union_set z
  refine ⟨u,fun x j m k => ?_⟩
  obtain ⟨y,i,e⟩ := r x m; obtain ⟨p,l,d⟩ := (e _).mpr k
  exact ⟨_,(h p).mpr ⟨_,i,l⟩,d⟩

def Hits (σ : ℕ → U) (p : Formula) (x y : U) := Real (update (update σ 0 x) 1 y) p

theorem grid_read {T : Type} {W : Relation T} {τ : ℕ → T} (x y : T) :
    grid.Real W (fun _ => True) (update (update τ 0 x) 1 y) (fun _ _ => False) ↔
    ∀ j, Mem W j (τ 2) → Graph.Entry W y x j := by
  have d := @ordered_read T W 0 8 7
  unfold GoodSlot R5KFairParameters.Conflict.TrueAt at d
  simp (disch := decide) only [grid,every_real,bounded,bel,Formula.Real,d,
    update_self,update_of_ne,Graph.Entry,Mem]

theorem grid_ok (σ : ℕ → U) : Real σ (Schema.collect grid) := by
  rw [Real,Schema.collect_real grid_small grid_fresh]
  obtain ⟨z,h⟩ := rows (σ 2) (σ 2)
  refine fun _ => ⟨z,fun x m => ?_⟩
  obtain ⟨y,j,t⟩ := h x m; exact ⟨y,j,(grid_read x y).mpr (fun _ => (t _).mpr)⟩

theorem grid_actual (τ : ℕ → Obj) : TrueAt τ (Schema.collect grid) := by
  rw [TrueAt,Schema.collect_real grid_small grid_fresh]
  obtain ⟨z,h⟩ := rows (τ 2).1 (τ 2).1
  refine fun _ => ⟨atom z,fun x m => ?_⟩
  obtain ⟨y,j,t⟩ := h x.1 (readback.mp m).2.2
  refine ⟨atom y,(read_atom _ _).mpr j,(grid_read x _).mpr ?_⟩
  intro i k
  have e := small_same grid_small (update (update (fun _ => (τ 2).1) 0 x.1) 1 y)
  simp only [Actual,TrueAt,Real,out,comp_update,grid_read] at e
  have a := e.mpr (fun _ => (t _).mpr) (atom i.1) ((read_atom _ _).mpr (readback.mp k).2.2)
  rwa [atom_fst (readback.mp k).1,atom_fst (readback.mp m).1] at a
theorem closed_pair {x y z : Obj} (p : Graph.Pair ambient z x y) : z.2 = [] := by
  obtain ⟨s,_,_,_,h⟩ := p
  exact (readback.mp ((h s).mpr (.inl rfl))).2.1

theorem closed_row {x y w : Obj} (h : RowOf ambient w x y) : y.2 = [] := by
  rcases h with ⟨_,p⟩|⟨_,_,_,p⟩ <;> exact closed_pair p

theorem row_back {w x y : Obj} (m : Mem ambient x w) (h : RowOf ambient w x y) :
    RowOf V w.1 x.1 y.1 := by
  have s := small_same R5KFairParameters.Conflict.small
    (update (update (fun _ => w.1) 0 x.1) 1 y.1)
  simp only [Actual,Real,TrueAt,out,comp_update] at s
  apply (request_read (σ := fun _ => w.1) _ _).mp
  apply s.mp
  apply (request_read (V := ambient) _ _).mpr
  simp only [comp_apply,atom_fst (readback.mp m).1,atom_fst (readback.mp m).2.1,atom_fst (closed_row h)]
  exact h


theorem capture (a : U) : ∃ z, ∀ x y, Mem V x a → RowOf V a x y → Mem V y z := by
  obtain ⟨s,h⟩ := union_set a
  obtain ⟨t,d⟩ := pair a a; obtain ⟨u,c⟩ := pair s t; obtain ⟨b,r⟩ := union_set u
  obtain ⟨z,j⟩ := square a b
  refine ⟨z,fun x y m e => ?_⟩
  have aux (v) (p : Graph.Pair V y x v) (k : Mem V v b) : Mem V y z := by
    change dec y ∈ dec z; rw [pair_iff.mp p]; exact entry_iff.mp (j _ _ m k)
  rcases e with ⟨_,p⟩|⟨v,l,_,p⟩
  · exact aux _ p ((r _).mpr ⟨_,(c _).mpr (.inr rfl),(d _).mpr (.inl rfl)⟩)
  exact aux _ p ((r _).mpr ⟨_,(c _).mpr (.inl rfl),(h _).mpr ⟨_,m,l⟩⟩)

theorem request_actual (τ : ℕ → Obj) : TrueAt τ (Schema.collect request) := by
  rw [TrueAt,Schema.collect_real R5KFairParameters.Conflict.small R5KFairParameters.Conflict.fresh]
  intro h
  obtain ⟨z,e⟩ := capture (τ 2).1
  refine ⟨atom z,fun x m => ?_⟩
  obtain ⟨y,t⟩ := h _ m
  have a := (request_read (σ := τ) (V := ambient) x y).mp t
  exact ⟨y,readback.mpr ⟨closed_row a,rfl,e _ _ (readback.mp m).2.2 (row_back m a)⟩,t⟩

end R5KFairEnlarge
