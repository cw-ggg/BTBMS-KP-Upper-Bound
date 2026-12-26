import R5UpperTranslationLayer

/-! 从数码与环境索引的节点方程取得 Parse.Well。允许关系符展开为辅助树。
    方程只涉及直接子码及当前槽，不使用外部结构递归。 -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace R5UpperTranslation
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} [LinearOrder (N L)]
    [_root_.Zero (N L)] (R : RawModel (E L))

abbrev Env (L : Layer V) := Bool → N L → Obj V

def push (σ : Env L) (s : Bool) (i : N L) (n : Obj V) : Env L :=
  fun t j => if t = s ∧ j = i then n else σ t j

omit [_root_.Zero (N L)] in
theorem push_slots {σ : Env L} {n m : Obj V} (s : Bool) (i : N L)
    (u : ∀ t j, Mem (inL V) (σ t j) n) (v : Check.Succ (inL V) n m) :
    ∀ t j, Mem (inL V) (push σ s i n t j) m := by
  intro t j
  apply (v _).mpr
  unfold push
  split
  · exact .inr rfl
  exact .inl (u _ _)

abbrev Image (L : Layer V) := N L → Obj V → Env L → Obj V → Prop

/-- `d` 是译后节点池。`I k n σ f` 记录在 n 个槽中以环境 σ 翻译 k 得到 f。
    关系符的具体展开留给原子译码器。 -/
structure Layout (d : Obj V) (I : Image L) : Prop where
  cover : ∀ f, Mem (inL V) f d → Good (inL V) d f ∨
    ∃ x k n σ, Syntax R x k ∧ I k n σ f
  child : ∀ {k n σ f}, I k n σ f → Parse.Child (inL V) d n f
  finite : ∀ {k n σ f}, I k n σ f → FiniteOrd (inL V) n
  slots : ∀ {k n σ f}, I k n σ f → ∀ s j, Mem (inL V) (σ s j) n
  atom : ∀ {k n σ f} (s : Bool), I k n σ f → R.left k = num R (if s then 2 else 0) →
    ∃ u, Node (inL V) f n (if s then 1 else 0) u ∧
      Graph.Pair (inL V) u (σ false (R.left (R.right k))) (σ s (R.right (R.right k)))
  rel : ∀ {k n σ f}, I k n σ f → R.left k = num R 1 → Good (inL V) d f
  neg : ∀ {k n σ f}, I k n σ f → R.left k = num R 3 → Child R k (R.right k) →
    ∃ g, Node (inL V) f n 2 g ∧ I (R.right k) n σ g
  and : ∀ {k n σ f}, I k n σ f → R.left k = num R 4 →
    Child R k (R.left (R.right k)) → Child R k (R.right (R.right k)) →
    ∃ u g t, Node (inL V) f n 3 u ∧ Graph.Pair (inL V) u g t ∧
      I (R.left (R.right k)) n σ g ∧ I (R.right (R.right k)) n σ t
  bind : ∀ {k n σ f} (s : Bool), I k n σ f → R.left k = num R (if s then 6 else 5) →
    Child R k (R.right (R.right k)) → ∃ g m, Node (inL V) f n 4 g ∧
      Check.Succ (inL V) n m ∧ I (R.right (R.right k)) m (push σ s (R.left (R.right k)) n) g

variable {R} {d : Obj V} {I : Image L} {x k : N L} {σ : Env L} {n f : Obj V}

theorem Layout.good (a : Layout R d I) (e : Syntax R x k) (i : I k n σ f) :
    Good (inL V) d f := by
  have c := a.finite i
  have u := a.slots i
  rcases e.root R with ⟨t,_⟩|⟨t,_⟩|⟨t,_⟩|⟨t,b,_⟩|⟨t,b,h,_⟩|⟨t,b,_⟩|⟨t,b,_⟩
  · obtain ⟨z,y,p⟩ := a.atom false i t
    exact ⟨n,z,c,.inl ⟨.inl y,_,_,p,u _ _,u _ _⟩⟩
  · exact a.rel i t
  · obtain ⟨z,y,p⟩ := a.atom true i t
    exact ⟨n,z,c,.inl ⟨.inr y,_,_,p,u _ _,u _ _⟩⟩
  · obtain ⟨g,v,w⟩ := a.neg i t b
    exact ⟨n,g,c,.inr (.inl ⟨v,a.child w⟩)⟩
  · obtain ⟨z,g,y,v,p,w,q⟩ := a.and i t b h
    exact ⟨n,z,c,.inr (.inr (.inl ⟨v,g,y,p,a.child w,a.child q⟩))⟩
  · obtain ⟨g,m,v,s,w⟩ := a.bind false i t b
    exact ⟨n,g,c,.inr (.inr (.inr ⟨v,m,s,a.child w⟩))⟩
  obtain ⟨g,m,v,s,w⟩ := a.bind true i t b
  exact ⟨n,g,c,.inr (.inr (.inr ⟨v,m,s,a.child w⟩))⟩

theorem Layout.well (a : Layout R d I) (i : I k n σ f) : Well (inL V) f n := by
  apply (a.child i).well
  intro t b
  rcases a.cover t b with g|⟨_,_,_,_,v,j⟩
  · exact g
  exact a.good v j

theorem Layout.at_row (a : Layout R d I) {h j : N L} (ok : Accepted L D h)
    (pos : Mem (inL V) j.val (R.S (top R h)).val) (i : I (stmt R h j) n σ f) :
    Well (inL V) f n ∧ Good (inL V) d f := by
  have w := (accepted_rows L R ok).2.1 j pos
  exact ⟨a.well i,a.good w.1 i⟩

end
end R5UpperTranslation
