import R5TranslateRowsDecode

/-! 与目标行号无关的局部输入。允许同一原式在不同环境下有不同的像。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TranslateRows
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5AdmissibleSemantics
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} [LinearOrder (N L)]
    [_root_.Zero (N L)] (R : RawModel (E L)) (h C : N L) (I : Image L)
    (ax : Obj V → Obj V → Prop)

/-- 在预算内为蕴涵提供同环境译本。只需当前后件已有译本的情形。 -/
def Expand := ∀ i a b p, Occurs R h i a (imp R b p) →
  ∀ (n : N L) σ f, budget R C (rank R i a) n → I p n.val σ f →
    ∃ t, I (imp R b p) n.val σ t

def Axioms := ∀ i, i < R.S (top R h) → Leaf R (slot R h i) →
  ∀ (n : N L) σ f, budget R C (rank R i 2) n → I (stmt R h i) n.val σ f →
    PropAx (inL V) n.val f ∨ ax n.val f

def WithLaw (a : Obj V → Obj V → Prop) (n f : Obj V) := a n f ∨ R5TruthLogic.Law (inL V) n f

variable {R h C I ax} {d T : Obj V} {i p n : N L} {a : ℕ} {σ : Env L} {f : Obj V}

theorem base (u : Decoder R d T I) (sh : Shifts R h I) (leaf : Axioms R h C I ax)
    (o : Occurs R h i a p) (b : budget R C (rank R i a) n) (l : I p n.val σ f)
    (e : Base R h i a p) : PropAx (inL V) n.val f ∨ WithLaw ax n.val f := by
  rcases e with ⟨rfl,rfl,v⟩|⟨rfl,x,g,q,⟨m,rfl⟩|⟨m,rfl⟩⟩
  · exact (leaf i o.1 v n σ f b l).imp_right Or.inl
  · exact .inr (.inr (u.distribution sh false o m l))
  exact .inr (.inr (u.distribution sh true o m l))

theorem site {P : Tape (Obj V)} (u : Decoder R d T I) (sh : Shifts R h I)
    (exp : Expand R h C I) (leaf : Axioms R h C I ax)
    (rows : ∀ k m g, P.At (inL V) L.H.natural k m g ↔ Rows R h C d T k m g)
    {k m : Obj V} (row : P.At (inL V) L.H.natural k m f) :
    Site R h P (WithLaw ax) k m f := by
  obtain ⟨i,a,p,n,o,b,rfl,rfl,r⟩ := (rows _ _ _).mp row
  obtain ⟨σ,l⟩ := (u.read _ _ _).mp r
  let read := fun q m g => (m = n.val ∧ I q n.val σ g) ∨
    (m = (R.S n).val ∧ ∃ s x, I q (R.S n).val (push σ s x n.val) g)
  refine ⟨i,a,p,read,o,.inl ⟨rfl,l⟩,?_,?_,base u sh leaf o b l,?_,?_⟩
  · rintro _ _ _ (⟨rfl,e⟩|⟨rfl,_,_,e⟩) <;> exact u.well e
  · rintro q m g ⟨j,z,y,t⟩ e
    have lt := earlier_rank R t y
    have prev {v : N L} {τ} (a' : budget R C (rank R j z) v) (c : I q v.val τ g) :
        ∃ j : N L, Mem (inL V) j.val (addr R C (rank R i a) n).val ∧
          P.At (inL V) L.H.natural j.val v.val g :=
      ⟨_,(order L R _ _).mp (addr_lt R a' lt n),(rows _ _ _).mpr
        ⟨_,_,_,_,t,a',rfl,rfl,(u.read _ _ _).mpr ⟨_,c⟩⟩⟩
    rcases e with ⟨rfl,c⟩|⟨rfl,_,_,c⟩
    · exact prev (copy R b lt).1 c
    exact prev (copy R b lt).2 c
  · rintro q _ ⟨j,z,y,t⟩
    obtain ⟨w,iw⟩ := exp j z q p t n σ f (copy R b (earlier_rank R t y)).1 l
    obtain ⟨g,f',ig,ip,v⟩ := u.imp iw
    obtain rfl := u.single l ip
    exact ⟨g,w,.inl ⟨rfl,ig⟩,.inl ⟨rfl,iw⟩,v⟩
  rintro q _ ⟨x,rfl|rfl⟩
  · obtain ⟨g,v,e⟩ := u.gen false l
    exact ⟨_,g,.inr ⟨rfl,false,x,v⟩,e⟩
  obtain ⟨g,v,e⟩ := u.gen true l
  exact ⟨_,g,.inr ⟨rfl,true,x,v⟩,e⟩

def cap (r : RawModel (E L)) (j m : N L) := add r m (rank r (top r j) 2)

theorem place (ok : Check R h) (u : Decoder R d T I) (sh : Shifts R h I)
    (exp : Expand R h (cap R h n) I) (leaf : Axioms R h (cap R h n) I ax)
    (last : I (lastProg.val R (R.right h)) n.val σ f) :
    ∃ (P : Tape (Obj V)) (k : N L), Mem (inL V) P.length L.H.natural ∧
      P.At (inL V) L.H.natural k.val n.val f ∧
      ∀ i m g, P.At (inL V) L.H.natural i m g → Site R h P (WithLaw ax) i m g := by
  obtain ⟨P,len,_,rows⟩ := tape R h (cap R h n) d T
  have b : budget R (cap R h n) (rank R (top R h) 2) n := le_rfl
  refine ⟨P,addr R _ _ n,?_,(rows _ _ _).mpr
    ⟨_,_,_,n,final_occurs R ok,b,rfl,rfl,(u.read _ _ _).mpr ⟨_,last⟩⟩,fun _ _ _ e =>
      site u sh exp leaf rows e⟩
  rw [len]; exact (limit R h _).property

end
end R5TranslateRows
