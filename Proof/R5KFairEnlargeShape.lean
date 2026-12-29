import R5KFairEnlargeOrder
set_option autoImplicit false
noncomputable section
namespace R5KFairEnlarge
open Function
open R5KFairOrdinal (Z digit digit_index small num upper large num_mem small_mem upper_mem large_mem)

abbrev Fam := Env → Z

def pack (f : Fam) (s : Env) := ZFSet.sUnion (ZFSet.range fun x => f (push x s))
theorem mem_pack (f : Fam) (s : Env) (z : Z) : z ∈ pack f s ↔ ∃ x, z ∈ f (push x s) := by
  simp [pack,ZFSet.mem_sUnion,ZFSet.mem_range]

def condSet (p : Env → Prop) (f : Fam) (s : Env) := ZFSet.sep (fun _ => p s) (f s)

inductive Shape where
  | base (b : Bool) (t : Term)
  | one (f : Shape)
  | join (f g : Shape)
  | guard (p : Test) (f : Shape)
  | bind (f : Shape)
  deriving Countable

noncomputable def read : Shape → Fam
  | .base b t => digit b ∘ get b t
  | .one f => fun s => {read f s}
  | .join f g => fun s => read f s ∪ read g s
  | .guard p f => condSet (holds p) (read f)
  | .bind f => pack (read f)

inductive F : ℕ → Fam → Prop
  | base (b : Bool) (t : Term) : F 0 (digit b ∘ get b t)
  | one {n f} : F n f → F (n+1) (fun s => {f s})
  | join {n m f g} : F n f → F m g → F (max n m+1) (fun s => f s ∪ g s)
  | guard {n p f} : Def p → F n f → F (n+1) (condSet p f)
  | bind {n f} : F n f → F (n+1) (pack f)

variable {n m : ℕ} {f g : Fam} {r : Env → Env}

theorem F.shape (h : F n f) : ∃ c, read c = f := by
  induction h with
  | base b t => exact ⟨.base b t,rfl⟩
  | one _ ih => obtain ⟨c,rfl⟩ := ih; exact ⟨.one c,rfl⟩
  | join _ _ ih jh => obtain ⟨c,rfl⟩ := ih; obtain ⟨d,rfl⟩ := jh; exact ⟨.join c d,rfl⟩
  | guard p _ ih => obtain ⟨a,rfl⟩ := p; obtain ⟨c,rfl⟩ := ih; exact ⟨.guard a c,rfl⟩
  | bind _ ih => obtain ⟨c,rfl⟩ := ih; exact ⟨.bind c,rfl⟩

theorem F.ren (h : F n f) (a : Ren r) : F n (f ∘ r) := by
  induction h generalizing r with
  | base b t => obtain ⟨v,e⟩ := a.term b t; rw [comp_assoc,e]; exact .base b v
  | one _ ih => exact (ih a).one
  | join _ _ ih jh => exact (ih a).join (jh a)
  | guard p _ ih => exact .guard (p.ren a) (ih a)
  | bind _ ih => exact (ih a.lift).bind

def ObjF (f : Fam) := ∃ n, F n f

def D := {x : Z | ObjF (fun _ => x)}

theorem count : D.Countable := by
  apply (Set.countable_range (fun c => read c (fun _ _ => 0))).mono
  rintro x ⟨_,h⟩; obtain ⟨c,rfl'⟩ := h.shape; exact ⟨_,congrFun rfl' _⟩

theorem ObjF.ren (h : ObjF f) (a : Ren r) : ObjF (f ∘ r) := by
  obtain ⟨_,j⟩ := h; exact ⟨_,j.ren a⟩
theorem ObjF.atEnv (h : ObjF f) (s : Env) : f s ∈ D := h.ren (.const s)
theorem ObjF.one (h : ObjF f) : ObjF (fun s => {f s}) := by obtain ⟨_,a⟩ := h; exact ⟨_,a.one⟩
theorem ObjF.join (h : ObjF f) (j : ObjF g) : ObjF (fun s => f s ∪ g s) := by
  obtain ⟨_,a⟩ := h; obtain ⟨_,b⟩ := j; exact ⟨_,a.join b⟩
theorem ObjF.guard {p} (h : ObjF f) (j : Def p) : ObjF (condSet p f) := by
  obtain ⟨_,a⟩ := h; exact ⟨_,.guard j a⟩
theorem ObjF.bind (h : ObjF f) : ObjF (pack f) := by obtain ⟨_,a⟩ := h; exact ⟨_,a.bind⟩
theorem ObjF.base (b : Bool) (t : Term) : ObjF (digit b ∘ get b t) := ⟨_,.base b t⟩
theorem ObjF.two (h : ObjF f) (j : ObjF g) : ObjF (fun s => {f s,g s}) := by
  convert h.one.join j.one using 1; funext s; ext; simp [ZFSet.mem_union]
theorem ObjF.pair (h : ObjF f) (j : ObjF g) : ObjF (fun s => ZFSet.pair (f s) (g s)) :=
  h.one.two (h.two j)

theorem natD (i : ℕ) : num i ∈ D := ObjF.base false (.lit i)
theorem highD (i : ℕ) : upper i ∈ D := ObjF.base true (.lit i)
theorem smallD : small ∈ D := highD 0
theorem largeD : large ∈ D := by
  have h : ObjF (fun _ => small) := smallD
  change ObjF (fun _ => large)
  convert h.join (ObjF.base true (.var 0)).one.bind using 1
  funext s; apply ZFSet.ext; intro z
  rw [large_mem,ZFSet.mem_union,mem_pack]; refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨i,rfl⟩; exact ⟨fun _ => i,ZFSet.mem_singleton.mpr rfl⟩
  rintro ⟨x,e⟩; exact ⟨x true,(ZFSet.mem_singleton.mp e).symm⟩

theorem ObjF.down (h : ObjF f) (s : Env) {x : Z} (m : x ∈ f s) : x ∈ D := by
  obtain ⟨_,a⟩ := h
  induction a generalizing s with
  | base b t =>
    cases b
    · obtain ⟨i,_,rfl⟩ := (num_mem _ _).mp m; exact natD _
    rcases (upper_mem _ _).mp m with e|⟨i,_,rfl⟩
    · obtain ⟨i,rfl⟩ := (small_mem _).mp e; exact natD _
    exact highD _
  | one a _ => rw [ZFSet.mem_singleton.mp m]; exact ObjF.atEnv ⟨_,a⟩ _
  | join _ _ ih jh => exact (ZFSet.mem_union.mp m).elim (ih s) (jh s)
  | guard _ _ ih => exact ih s (ZFSet.mem_sep.mp m).1
  | bind _ ih => obtain ⟨_,e⟩ := (mem_pack _ _ _).mp m; exact ih _ e
end R5KFairEnlarge
