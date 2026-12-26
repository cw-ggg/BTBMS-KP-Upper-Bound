import R5TranslateLowHead
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateLow
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateVerified
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics
open R5UpperTruth (Frame MemAt EqualTruth Both memAt_iff)
open R5TranslatePool (Diagram AtomRule Maps)
open R5TranslateRows (Decoder succ)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {F : Frame L} {G : L.M} {J : F.Context G}
    {A : AtomRule (inL V)} {Q : Diagram R A} {Y : Obj V}
    {p q x y d w n : N L} {f g v : Obj V} {σ : Env L}

abbrev I (J : F.Context G) (Q : Diagram R A) : Image L :=
  fun p m σ f => Sub (inL V) J.n m ∧ Q.I p m σ f

def domain (F : Frame L) : ℕ → Obj V
  | 0 => L.H.natural
  | 1 => F.B.D.val
  | _ => F.fam

structure Tags (J : F.Context G) (Q : Diagram R A) : Prop where
  tag : ∀ k, k ≤ 2 → ∀ {n σ f x}, Q.I (Rel R (num R k) x x) n σ f →
    MemAt (inL V) n f (σ false x) (J.σ (R5TranslateImp.domain k))
  bel : ∀ k, k=3 ∨ k=4 → ∀ {n σ f x y}, Q.I (Rel R (num R k) x y) n σ f →
    MemAt (inL V) n f (σ false x) (σ false y)

open R5TranslateSymbols (ruleFor Compatible recover_atom)

theorem tags {a b : N L} (ok : Compatible R J a b) (D : AtomRule (inL V))
    (Q : Diagram R (ruleFor J R D a b)) : Tags J Q := by
  have atom (k : ℕ) (hk : k < 5) {n σ f x y}
      (i : Q.I (Rel R (num R k) x y) n σ f) : R5TranslateImp.Atom J n k (σ false x) (σ false y) f := by
    obtain ⟨_,_,_,m,t⟩ := i
    apply recover_atom J R D ok
    simpa only [R5TranslateEnd.env,if_pos hk,R5TranslateVerified.Rel,R.left_pair,R.right_pair]
      using Q.rel m t (R.left_pair _ _)
  constructor
  · intro k hk n σ f x i
    have h := atom k (by omega) i
    have : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases this with rfl|rfl|rfl <;> cases h with | mem u v => exact ⟨_,u,v⟩
  intro k hk n σ f x y i
  have h := atom k (by omega) i
  rcases hk with rfl|rfl <;> cases h with | mem u v => exact ⟨_,u,v⟩

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem domain_entry (J : F.Context G) (k : ℕ) (hk : k ≤ 2) :
    Graph.Entry (inL V) J.v (J.σ (R5TranslateImp.domain k)) (domain F k) := by
  have : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases this with rfl|rfl|rfl <;> simp only [domain]
  · exact J.numbers ▸ J.fit 0
  · exact J.reals ▸ J.fit 1
  exact J.families ▸ J.fit 6

variable (D : Decoder R Q.d Y Q.I) (T : Tags J Q)

theorem entry_and (D : Decoder R Q.d Y Q.I) {m : Obj V} (i : Q.I (Con R p q) m σ f)
    (a : Graph.Entry (inL V) F.t f v) : ∃ r s, Q.I p m σ r ∧ Q.I q m σ s ∧
      Graph.Entry (inL V) F.t r v ∧ Graph.Entry (inL V) F.t s v := by
  obtain ⟨_,r,s,b,k,l,h⟩ := D.and i
  exact ⟨_,_,l,h,(conj_iff k).mp (at_node L.H.innerCore F.row b a)⟩

def Typed (F : Frame L) (σ : Env L) (v : Obj V) (k : ℕ) (x : N L) :=
  ∃ y, Graph.Entry (inL V) v (σ false x) y ∧ Mem (inL V) y (domain F k)

include T in
theorem read_tag (k : ℕ) (hk : k≤2) (i : Q.I (Rel R (num R k) x x) n.val σ f)
    (mv : Mem (inL V) v F.d) (sub : Sub (inL V) J.v v) (lv : Graph.OnDomain (inL V) v n.val)
    (a : Graph.Entry (inL V) F.t f v) : Typed F σ v k x := by
  obtain ⟨y,_,e⟩ := ((fits_iff F.row mv).mpr lv).1 _ (Q.layout.slots i false x)
  exact ⟨y,e,(memAt_iff L.H.innerCore F.row (T.tag _ hk i) mv lv e
    (sub.move (domain_entry J k hk))).2.mp a⟩
end
end R5TranslateLow
