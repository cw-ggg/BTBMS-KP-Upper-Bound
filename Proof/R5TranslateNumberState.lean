import R5TranslateVerified
import R5TranslateImp
import R5TranslateLeavesAtom
import R5TranslatePool

/-! 带标记翻译中一次实际递归调用。槽的分离在原数域内证明。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5TranslateNumber
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5TranslateVerified
open R5TranslateEnd (mark digits)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
  [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
  {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)

theorem grow (i : N L) : i < R.S i := by rw [R.s]; exact R.M.lt_next _

theorem above {d b : N L} (a : Address R d b) : ∀ i, i < b → R.S d < first R d i := by
  have fn : Geo.Fn R.M (first R d) := R5TranslateRows.fn_arith R
    (fun e i => dst R false e i) (destP false).code
    (fun _ _ => (R.total _ (destP false).ns _).choose_spec) _
  have k := (R.M.idFn.lt (R.M.K b)).imp ((R.M.K (R.S d)).lt fn)
  apply R.M.ind k
  · intro _; rw [← R.z,a.1]; exact grow R _
  intro i ih h
  rw [← R.s] at h ⊢
  have u := (grow R i).trans h
  rw [(a.2 _ u).1]
  exact (((ih u).trans (grow R _)).trans (grow R _)).trans (grow R _)

structure Call (b l e p : N L) : Prop where
  tree : Syntax R R.zero p
  bound : p < b
  span : Fits R l e p
  forest : Forest R l b

def Room (b e p : N L) := ∀ s i, i < b → R.S (dep R p) < dst R s e i

def Tracks (b e : N L) (σ ρ : Env L) (v : Obj V) := ∀ s i, i < b →
  Graph.Entry (inL V) v (σ false (dst R s e i)) (ρ s i)

structure State (b l e p n : N L) (σ ρ : Env L) (v : Obj V) : Prop extends Call R b l e p where
  room : Room R b e p
  track : Tracks R b e σ ρ v
  mv : Mem (inL V) v F.d
  sub : Sub (inL V) J.v v
  len : Graph.OnDomain (inL V) v n.val

variable {R J} {b l e p q n x y u : N L} {σ ρ : Env L} {v : Obj V}

theorem Call.node (a : Call R b l e p) : Node R b l e p :=
  a.forest _ a.bound a.tree.1 _ a.span.1 a.span.2

theorem Call.child (a : Call R b l e p) (h : Child R p q) (s : Fits R l u q) : Call R b l u q :=
  ⟨a.tree.child R h,h.1.trans a.bound,s,a.forest⟩

theorem State.down (a : State R J b l e p n σ ρ v) (h : Child R p q)
    (s : Fits R l e q) (d : dep R q ≤ dep R p) : State R J b l e q n σ ρ v := by
  refine ⟨a.toCall.child h s,fun t i m => lt_of_le_of_lt ?_ (a.room t i m),a.track,a.mv,a.sub,a.len⟩
  rw [R.s,R.M.next,R.M.lt_next_iff]; exact d

def fresh (R : RawModel (E L)) (q : N L) := R.S (R.S (dep R q))

theorem State.bind (a : State R J b l e p n σ ρ v) {s : Bool} (h : Child R p q)
    (d : Quant R s b l e p x q) {w z : Obj V} (m : Mem (inL V) w F.d)
    (ap : Val.Append (inL V) v z w) :
    State R J b l (ext R s e x (fresh R q)) q (R.S n)
      (push σ false (fresh R q) n.val) (push ρ s x z) w := by
  have stay (t i) (hi : i < b) (ne : ¬(t = s ∧ i = x)) :
      dst R t (ext R s e x (fresh R q)) i = dst R t e i := by
    by_cases ht : t = s
    · subst t; exact ((d.2.1 i hi).2.1 (fun a => ne ⟨rfl,a⟩)).2
    obtain rfl : t = !s := by cases t <;> cases s <;> simp_all
    exact (d.2.1 i hi).2.2.2
  have diff (t i) (hi : i < b) : fresh R q < dst R t e i := by
    have j := a.room t i hi
    rw [d.1] at j; exact j
  have hit (hi : x < b) : dst R s (ext R s e x (fresh R q)) x = fresh R q :=
    ((d.2.1 x hi).1 rfl).2
  refine ⟨a.toCall.child h d.2.2.1,?_,?_,m,fun _ r => R5AdmissibleSemantics.app_sub ap _ (a.sub _ r),
    Truth.kp_push_length L.H.innerCore F.row m a.len (R5TranslateRows.succ R n) ap⟩
  · intro t i hi
    by_cases c : t=s ∧ i=x
    · obtain ⟨rfl,rfl⟩ := c
      rw [hit hi]; exact grow R _
    rw [stay t i hi c]; exact (grow R _).trans (diff t i hi)
  intro t i hi
  by_cases c : t=s ∧ i=x
  · obtain ⟨rfl,rfl⟩ := c
    rw [hit hi]; simp only [push,and_self,↓reduceIte]
    exact (ap.kp_entry L.H.innerCore a.len).mpr (.inr ⟨rfl,rfl⟩)
  rw [stay t i hi c]
  simp only [push,if_neg c,true_and,if_neg (diff t i hi).ne']
  exact (R5AdmissibleSemantics.app_sub ap).move (a.track t i hi)

omit [_root_.Zero (N L)] in
theorem max_bounds (a : MaxEq x y u) : x ≤ u ∧ y ≤ u := by
  rcases a with ⟨h,rfl⟩|⟨h,rfl⟩
  · exact ⟨le_rfl,le_of_not_gt h⟩
  exact ⟨h.le,le_rfl⟩
end
end R5TranslateNumber
