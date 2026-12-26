import R5TranslateEndBuild

/-! 两个实参、域常量和程序图的槽。程序图只在数域上读，
    两个输入的守卫保证其他对象上的任意图项不会影响语义。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5TranslateImp
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second BoundedDef Parse Truth Formula
open R5AdmissibleModel R5AdmissibleSemantics R5UpperKB R5TranslateEnd
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
  {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)

/-- 8 至 12 是前缀中的名称，实际槽由 J.σ 给出。 -/
def port (k : ℕ) := 8 + min k 4

def Graphs (u : ℕ → N L → N L → Prop) := ∀ k (x y : N L),
  Graph.Entry (inL V) (J.ρ (port k)).val x.val y.val ↔ u k x y

def relation : ℕ → Formula
  | 0 | 1 | 2 => bel 0 2
  | 3 | 4 => bel 0 1
  | _ + 5 => .and (bel 0 2) (.and (bel 1 2) (Graph.entry 3 0 1))

def domain : ℕ → ℕ
  | 1 => 1
  | 2 => 6
  | _ => 0

def args {X : Type} (s : ℕ → X) (k : ℕ) (i j : X) : ℕ → X
  | 0 => i
  | 1 => j
  | 2 => s (domain k)
  | _ => s (port (k-5))

def Atom (n : Obj V) (k : ℕ) (i j f : Obj V) :=
  R5UpperTruth.Build (inL V) n (args J.σ k i j) (relation k) f

theorem matrix (k : ℕ) : Matrix false (relation k) := by
  match k with
  | 0 | 1 | 2 | 3 | 4 => exact .mem _ _
  | _ + 5 => exact .both (.mem _ _) (.both (.mem _ _) (Pure.entry_matrix _ _ _))

variable {n i j f v : Obj V} {u : ℕ → N L → N L → Prop}

theorem make_atom (k : ℕ) (fn : FiniteOrd (inL V) n) (i j : Obj V) : ∃f, Atom J n k i j f :=
  R5UpperTruth.build L.H.innerCore (matrix k) fn _

theorem relation_real (graphs : Graphs J u) (k : ℕ) (x y : F.C) :
    EdgeCode.Sat (inner (inL V) F.c) (relation k) (args J.ρ k x y) ↔ onC F u k x y := by
  match k with
  | 0 =>
    change Mem (inL V) x.val (J.ρ 0).val ↔ Mem (inL V) x.val L.H.natural
    rw [J.numbers]
  | 1 =>
    change Mem (inL V) x.val (J.ρ 1).val ↔ Mem (inL V) x.val F.B.D.val
    rw [J.reals]
  | 2 =>
    change Mem (inL V) x.val (J.ρ 6).val ↔ Mem (inL V) x.val F.fam
    rw [J.families]
  | 3 | 4 => exact Iff.rfl
  | k + 5 =>
    rw [relation,EdgeCode.Sat,Real,Real,Graph.entry_real]
    change Mem (inL V) x.val (J.ρ 0).val ∧ Mem (inL V) y.val (J.ρ 0).val ∧
      Graph.Entry (inner (inL V) F.c) (J.ρ (port k)) x y ↔
        ∃ a b : N L, a.val=x.val ∧ b.val=y.val ∧ u k a b
    rw [J.numbers,F.passage.entry]
    change _ ∧ _ ∧ Graph.Entry (inL V) (J.ρ (port k)).val x.val y.val ↔ _
    constructor
    · rintro ⟨a,b,t⟩
      exact ⟨⟨_,a⟩,⟨_,b⟩,rfl,rfl,(graphs _ _ _).mp t⟩
    rintro ⟨a,b,u,w,t⟩
    rw [← u,← w]
    exact ⟨a.property,b.property,(graphs _ _ _).mpr t⟩

theorem atom_iff (graphs : Graphs J u) {k : ℕ} (a : Atom J n k i j f)
    (mv : Mem (inL V) v F.d) (sub : Sub (inL V) J.v v) (len : Graph.OnDomain (inL V) v n)
    {x y : F.C} (xi : Graph.Entry (inL V) v i x.val) (yj : Graph.Entry (inL V) v j y.val) :
    Well (inL V) f n ∧ (Graph.Entry (inL V) F.t f v ↔ onC F u k x y) := by
  have fit : Truth.Match (inL V) F.c v (args J.σ k i j) (args J.ρ k x y) := by
    intro l
    match l with
    | 0 => exact xi
    | 1 => exact yj
    | 2 => exact sub.move (J.fit (domain k))
    | _ + 3 => exact sub.move (J.fit (port (k-5)))
  obtain ⟨_,fn,l,_⟩ := (F.row.1.1 _).mp mv
  obtain rfl := L.H.innerCore.same_length len l
  have u := R5UpperTruth.interpret L.H.innerCore F.row a fn (fun l => len.domain (fit l))
  exact ⟨u.1,(u.2 v mv len _ fit).trans (relation_real J graphs k x y)⟩

end
end R5TranslateImp
