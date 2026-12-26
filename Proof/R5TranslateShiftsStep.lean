import R5TranslateShiftsAtom

/-! `Allowed` 只在当前子式不自由读到指定名字时允许该名字例外。
    遮蔽名字的量词会在两边同时覆盖例外。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateShifts
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA R5TruthScheme R5TranslatePool R5AdmissibleModel R5UpperTranslation R5UpperKB
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {s : Bool} {x k j : N L} {h n m base : Obj V} {σ τ : Env L}

def Allowed (R : RawModel (E L)) (s : Bool) (x : N L) (h : Obj V) (k : N L) (σ τ : Env L) :=
  ∀ t i, Slot (inL V) h (σ t i) (τ t i) ∨ t=s ∧ i=x ∧ ¬ Free R s x k

theorem Allowed.need (a : Allowed R s x h k σ τ) {t : Bool} {i : N L}
    (used : t=s → i=x → Free R s x k) : Slot (inL V) h (σ t i) (τ t i) := by
  rcases a t i with y|⟨rfl,rfl,z⟩
  · exact y
  exact (z (used rfl rfl)).elim

theorem Allowed.down (a : Allowed R s x h k σ τ) (v : Free R s x j → Free R s x k) :
    Allowed R s x h j σ τ := by
  intro t i
  exact (a t i).imp_right fun e => ⟨e.1,e.2.1,mt v e.2.2⟩

theorem Allowed.bind (a : Allowed R s x h k σ τ) (l : Lift (inL V) h n m)
    (b : Bool) (y : N L) (v : ¬(s=b ∧ x=y) → Free R s x j → Free R s x k) :
    Allowed R s x h j (push σ b y n) (push τ b y m) := by
  intro t i
  unfold push
  split
  · exact .inl (l.slot L.H.innerCore)
  next e =>
    rcases a t i with u|⟨rfl,rfl,z⟩
    · exact .inl u
    exact .inr ⟨rfl,rfl,mt (v e) z⟩

variable {D : AtomRule (inL V)} (Q : Diagram R D)

def Claim (s : Bool) (x : N L) (h : Obj V) (k : N L) :=
  ∀ ⦃n m σ τ f g⦄, Lift (inL V) h n m → Q.I k n σ f → Q.I k m τ g → Allowed R s x h k σ τ →
    R5TruthScheme.Shift (inL V) h f g

theorem step (t : Templates D base) (u : Sub (inL V) base h) (a : Syntax R x k)
    (ih : ∀j, Child R k j → Claim Q s x h j) : Claim Q s x h k := by
  intro n m σ τ f g l p q e
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  let y := Q.layout
  let H := L.H.innerCore
  let A := R.left (R.right k)
  let B := R.right (R.right k)
  have bind (b : Bool) (z : R.left k = num R (if b then 6 else 5)) (c : Child R k B)
      (v : ¬(s=b ∧ x=A) → Free R s x B → Free R s x k) : R5TruthScheme.Shift (inL V) h f g := by
    obtain ⟨_,_,o,r,w⟩ := y.bind b p z c
    obtain ⟨_,_,o',r',w'⟩ := y.bind b q z c
    have d := ih _ c (l.more H r r') w w' (e.bind l b A v)
    exact (Built.ex H ⟨y.well w,y.well w',d⟩ (y.finite p) (y.finite q) o o' r r' (l.slot H)).2.2
  rcases a.root R with ⟨z,w,_⟩|⟨z,w,_⟩|⟨z,w,v⟩|⟨z,c,w,v⟩|⟨z,c,d,w,v⟩|⟨z,c,w,v⟩|⟨z,c,w,v⟩
  · obtain ⟨_,o,r⟩ := y.atom false p z
    obtain ⟨_,o',r'⟩ := y.atom false q z
    have i := e.need (t:=false) (i:=A) fun r b => by rw [← r]; exact w.mpr (.inl b.symm)
    have j := e.need (t:=false) (i:=B) fun r b => by rw [← r]; exact w.mpr (.inr b.symm)
    exact (Built.atom H (y.finite p) (y.finite q) (y.slots p _ _) (y.slots p _ _)
      (y.slots q _ _) (y.slots q _ _) i j r r' (.inl ⟨o,o'⟩)).2.2
  · have i := e.need (t:=false) (i:=R.left B) fun r b => by rw [← r]; exact w.mpr (.inl b.symm)
    have j := e.need (t:=false) (i:=R.right B) fun r b => by rw [← r]; exact w.mpr (.inr b.symm)
    obtain ⟨_,_,_,v,r⟩ := p
    obtain ⟨_,_,_,v',r'⟩ := q
    exact (t.atom H u l v.fin v'.fin (v.slot _ _) (v.slot _ _) (v'.slot _ _) (v'.slot _ _)
      i j (Q.rel v r z) (Q.rel v' r' z)).2.2
  · obtain ⟨_,o,r⟩ := y.atom true p z
    obtain ⟨_,o',r'⟩ := y.atom true q z
    have i := e.need (t:=false) (i:=A) fun r b => by rw [← r]; exact w.mpr b.symm
    have j := e.need (t:=true) (i:=B) fun r b => by rw [← r]; exact v.mpr b.symm
    exact (Built.atom H (y.finite p) (y.finite q) (y.slots p _ _) (y.slots p _ _)
      (y.slots q _ _) (y.slots q _ _) i j r r' (.inr ⟨o,o'⟩)).2.2
  · obtain ⟨_,o,r⟩ := y.neg p z c
    obtain ⟨_,o',r'⟩ := y.neg q z c
    have a' := ih _ c l r r' (e.down (by cases s; exact w.mpr; exact v.mpr))
    exact (Built.neg H ⟨y.well r,y.well r',a'⟩ o o').2.2
  · obtain ⟨_,_,_,o,r,m₁,m₂⟩ := y.and p z c d
    obtain ⟨_,_,_,o',r',m₁',m₂'⟩ := y.and q z c d
    have a₁ := ih _ c l m₁ m₁' (e.down (by
      cases s
      · exact fun f => w.mpr (.inl f)
      exact fun f => v.mpr (.inl f)))
    have a₂ := ih _ d l m₂ m₂' (e.down (by
      cases s
      · exact fun f => w.mpr (.inr f)
      exact fun f => v.mpr (.inr f)))
    exact (Built.conj H ⟨y.well m₁,y.well m₁',a₁⟩ ⟨y.well m₂,y.well m₂',a₂⟩ o o' r r').2.2
  · apply bind false z c
    cases s
    · exact fun a f => w.mpr ⟨fun b => a ⟨rfl,b⟩,f⟩
    exact fun _ => v.mpr
  apply bind true z c
  cases s
  · exact fun _ => w.mpr
  exact fun a f => v.mpr ⟨fun b => a ⟨rfl,b⟩,f⟩

end
end R5TranslateShifts
