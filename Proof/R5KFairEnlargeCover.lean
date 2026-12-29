import R5KFairEnlargeTree
set_option autoImplicit false
noncomputable section
namespace R5KFairEnlarge
open Function
open R5KFairOrdinal (Z num upper small num_mem small_mem upper_mem)
open OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA.Second

def Agree (d : ℕ) (s t : Env) := ∀ i < d, s i = t i

def Local {α : Type*} (f : Env → α) := ∃ d, ∀ s t, Agree d s t → f s = f t

variable {α : Type*} {β : Type*} {γ : Type*} {f : Env → α} {g : Env → β}

theorem Local.map (h : Local f) (u : α → β) : Local (fun s => u (f s)) := by
  obtain ⟨d,r⟩ := h; exact ⟨d,fun _ _ e => congrArg u (r _ _ e)⟩

theorem Local.combine (h : Local f) (j : Local g) (u : α → β → γ) :
    Local (fun s => u (f s) (g s)) := by
  obtain ⟨n,a⟩ := h; obtain ⟨m,b⟩ := j
  exact ⟨max n m,fun s t e => congrArg₂ u (a s t (fun i l => e i (by omega)))
    (b s t (fun i l => e i (by omega)))⟩

theorem Local.bind (h : Local f) (u : (Point → α) → β) : Local (fun s => u (fun x => f (push x s))) := by
  obtain ⟨n,a⟩ := h
  refine ⟨n,fun s t e => congrArg u (funext fun x => a _ _ ?_)⟩
  rintro (_|i) l; rfl; exact e _ (by omega)

theorem local_get (b : Bool) (t : Term) : Local (get b t) := by
  cases t with
  | lit => exact ⟨0,fun _ _ _ => rfl⟩
  | var i => exact ⟨i+1,fun _ _ e => congrFun (e i (Nat.lt_succ_self i)) b⟩

theorem Def.locality {p : Env → Prop} (h : Def p) : Local p := by
  obtain ⟨a,rfl⟩ := h
  induction a with
  | lt b t v => exact (local_get b t).combine (local_get b v) (· < ·)
  | neg _ ih => exact ih.map Not
  | both _ _ ih jh => exact ih.combine jh And
  | ex _ ih => exact ih.bind Exists

theorem ObjF.locality {f : Fam} (h : ObjF f) : Local f := by
  obtain ⟨_,a⟩ := h
  induction a with
  | base b t => exact (local_get b t).map (R5KFairOrdinal.digit b)
  | one _ ih => exact ih.map (fun z => ({z} : Z))
  | join _ _ ih jh => exact ih.combine jh (· ∪ ·)
  | guard p _ ih => exact p.locality.combine ih (fun t z => ZFSet.sep (fun _ => t) z)
  | bind _ ih => exact ih.bind (fun v => ZFSet.sUnion (ZFSet.range v))

theorem ObjF.range {f : Fam} (h : ObjF f) : ∃ z, ∀ s, f s ∈ dec z := by
  have aux (n : ℕ) : ∃ g, ObjF g ∧ ∀ s t, (∀ i, s (n+i) = t i) → f s ∈ g t := by
    induction n with
    | zero =>
      refine ⟨_,h.one,fun s t e => ZFSet.mem_singleton.mpr (congrArg f (funext ?_))⟩
      intro i; simpa using e i
    | succ n ih =>
      obtain ⟨g,j,a⟩ := ih; refine ⟨_,j.bind,fun s t e => (mem_pack _ _ _).mpr ⟨s n,a _ _ ?_⟩⟩
      rintro (_|i); rfl; rw [push,← e,show n+(i+1) = n+1+i by omega]
  obtain ⟨d,e⟩ := h.locality; obtain ⟨g,j,a⟩ := aux d
  let t : Env := fun _ _ => 0
  refine ⟨code (show Fine (g t) from j.atEnv _),fun s => ?_⟩
  let r : Env := fun i => if i < d then s i else t i
  rw [dec_code,e s r (fun i l => by simp [r,l])]; exact a _ _ (by simp [r,t])

inductive Cover : Set Z → Prop
  | ran {f : Fam} : ObjF f → Cover (Set.range f)
  | join {x y} : Cover x → Cover y → Cover (x ∪ y)
  | sub {x y} : Cover x → y ⊆ x → Cover y

variable {x y : Set Z}

theorem Cover.digits : Cover {z : Z | ∃ b i, R5KFairOrdinal.digit b i = z} := by
  apply ((Cover.ran (.base false (.var 0))).join (.ran (.base true (.var 0)))).sub
  rintro _ ⟨(_|_),i,rfl⟩
  · exact .inl ⟨fun _ _ => i,rfl⟩
  exact .inr ⟨fun _ _ => i,rfl⟩

theorem ObjF.cover {f : Fam} (h : ObjF f) : Cover {z : Z | ∃ s, z ∈ f s} := by
  obtain ⟨_,a⟩ := h
  induction a with
  | base b t =>
    apply Cover.digits.sub; rintro z ⟨s,m⟩
    cases b
    · obtain ⟨i,_,rfl⟩ := (num_mem _ _).mp m; exact ⟨false,i,rfl⟩
    rcases (upper_mem _ _).mp m with j|⟨i,_,rfl⟩
    · obtain ⟨i,rfl⟩ := (small_mem _).mp j; exact ⟨false,i,rfl⟩
    exact ⟨true,i,rfl⟩
  | one h _ =>
    apply (Cover.ran ⟨_,h⟩).sub; rintro z ⟨s,m⟩; exact ⟨s,(ZFSet.mem_singleton.mp m).symm⟩
  | join _ _ ih jh =>
    apply (ih.join jh).sub; rintro z ⟨s,m⟩
    exact (ZFSet.mem_union.mp m).imp (fun j => ⟨s,j⟩) (fun j => ⟨s,j⟩)
  | guard _ _ ih =>
    apply ih.sub; rintro z ⟨s,m⟩; exact ⟨s,(ZFSet.mem_sep.mp m).1⟩
  | bind _ ih =>
    apply ih.sub; rintro z ⟨s,m⟩; obtain ⟨_,j⟩ := (mem_pack _ _ _).mp m; exact ⟨_,j⟩

theorem Cover.bound (h : Cover x) : ∃ i, x ⊆ (dec i).toSet := by
  induction h with
  | ran j => obtain ⟨i,r⟩ := j.range; exact ⟨i,by rintro _ ⟨_,rfl⟩; exact r _⟩
  | sub _ e ih => obtain ⟨i,r⟩ := ih; exact ⟨i,e.trans r⟩
  | join _ _ ih jh =>
    obtain ⟨i,a⟩ := ih; obtain ⟨j,b⟩ := jh
    have d := ObjF.join (decode i) (decode j)
    refine ⟨code (show Fine (dec i ∪ dec j) from d),?_⟩
    rw [dec_code]; exact fun _ m => ZFSet.mem_union.mpr (m.imp (@a _) (@b _))

theorem cover_iff : Cover x ↔ ∃ i, x ⊆ (dec i).toSet := by
  refine ⟨Cover.bound,?_⟩
  rintro ⟨i,e⟩; apply (ObjF.cover (decode i)).sub
  exact fun _ m => ⟨fun _ _ => 0,e m⟩

def Chosen (σ : ℕ → U) (q : Formula) (g : U → U) := ∀ x, Mem V x (σ 2) → Hits σ q x (g x)

def Output (σ : ℕ → U) (g : U → U) := (dec ∘ g) '' {x | Mem V x (σ 2)}

theorem gap_characterization {σ : ℕ → U} {q : Formula} : Gap σ q ↔ (∃ g, Chosen σ q g) ∧
    ∀ g, Chosen σ q g → ¬Cover (Output σ g) := by
  constructor
  · intro h; choose! g t using h.1
    refine ⟨⟨g,t⟩,fun u e j => ?_⟩
    obtain ⟨z,r⟩ := j.bound; obtain ⟨x,m,f⟩ := h.2 z
    exact f _ (r ⟨x,m,rfl⟩) (e _ m)
  rintro ⟨⟨g,t⟩,j⟩; refine ⟨fun x m => ⟨_,t _ m⟩,fun z => ?_⟩
  by_contra! h; choose! u e d using h
  apply j u d; apply cover_iff.mpr
  exact ⟨z,by rintro _ ⟨x,m,rfl⟩; exact e x m⟩

end R5KFairEnlarge
