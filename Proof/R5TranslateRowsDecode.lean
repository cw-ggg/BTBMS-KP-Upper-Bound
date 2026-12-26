import R5TranslateRowsTape

/-! 局部译码只读原式构造子。由三个原始构造子的方程恢复 MP、全称化与分配叶。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TranslateRows
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5AdmissibleSemantics
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} [LinearOrder (N L)]
    [_root_.Zero (N L)] (R : RawModel (E L))

def tag (s : Bool) : ℕ := if s then 6 else 5

def conj (p q : N L) := R.pair (num R 4) (R.pair p q)

theorem succ (n : N L) : Check.Succ (inL V) n.val (R.S n).val := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  intro z
  constructor
  · intro m
    let y : N L := ⟨z,L.H.innerCore.ord.1 _ (R.S n).property _ m⟩
    have u := (order L R y (R.S n)).mpr m
    rw [R.s] at u
    exact (R.M.cleave u).imp (order L R y n).mp (congrArg Subtype.val)
  rintro (m|rfl)
  · let y : N L := ⟨z,L.H.innerCore.ord.1 _ n.property _ m⟩
    apply (order L R y _).mp
    rw [R.s]; exact ((order L R y n).mpr m).trans (R.M.lt_next n)
  apply (order L R n _).mp
  rw [R.s]; exact R.M.lt_next n

/-- `I` 保留环境以便逐项对齐。集合图只需记录抹去环境后的像。 -/
structure Decoder (d T : Obj V) (I : Image L) : Prop where
  read : ∀ p (n : N L) f, Read R d T p n f ↔ ∃ σ, I p n.val σ f
  well : ∀ {p n σ f}, I p n σ f → Well (inL V) f n
  single : ∀ {p n σ f g}, I p n σ f → I p n σ g → f = g
  neg : ∀ {p n σ f}, I (R5UpperTranslation.neg R p) n σ f →
    ∃ g, Node (inL V) f n 2 g ∧ I p n σ g
  and : ∀ {p q n σ f}, I (conj R p q) n σ f →
    ∃ z g t, Node (inL V) f n 3 z ∧ Graph.Pair (inL V) z g t ∧ I p n σ g ∧ I q n σ t
  bind : ∀ (s : Bool) {x p} {n : N L} {σ f}, I (ex R (tag s) x p) n.val σ f →
    ∃ g, Node (inL V) f n.val 4 g ∧ I p (R.S n).val (push σ s x n.val) g

variable {R} {d T : Obj V} {I : Image L} {p q x n : N L} {σ : Env L} {f : Obj V}

theorem Decoder.imp (u : Decoder R d T I) {m : Obj V}
    (l : I (R5UpperTranslation.imp R p q) m σ f) :
    ∃ g t, I p m σ g ∧ I q m σ t ∧ Imp (inL V) m f g t := by
  obtain ⟨y,a,k⟩ := u.neg l
  obtain ⟨z,g,h,b,r,v,w⟩ := u.and k
  obtain ⟨t,c,e⟩ := u.neg w
  exact ⟨g,t,v,e,y,z,h,a,b,r,c⟩

theorem Decoder.gen (u : Decoder R d T I) (s : Bool)
    (l : I (R5UpperTranslation.gen R (tag s) x p) n.val σ f) :
    ∃ g, I p (R.S n).val (push σ s x n.val) g ∧ Gen (inL V) n.val f (R.S n).val g := by
  obtain ⟨y,a,k⟩ := u.neg l
  obtain ⟨z,b,v⟩ := u.bind s k
  obtain ⟨g,c,e⟩ := u.neg v
  exact ⟨g,e,y,z,a,b,succ R n,c⟩

def distCode (r : RawModel (E L)) (s : Bool) (x p q : N L) :=
  imp r (gen r (tag s) x (imp r p q)) (imp r (ex r (tag s) x p) q)

def Shifts (r : RawModel (E L)) (h : N L) (J : Image L) :=
  ∀ (i : N L) (s : Bool) x p q, Occurs r h i 1 (distCode r s x p q) → ¬Free r s x q →
  ∀ (n : N L) σ a b, J q n.val σ a → J q (r.S n).val (push σ s x n.val) b →
    R5TruthScheme.Shift (inL V) n.val a b

theorem Decoder.distribution (u : Decoder R d T I) {h i : N L} (sh : Shifts R h I)
    (s : Bool) (o : Occurs R h i 1 (distCode R s x p q)) (free : ¬Free R s x q)
    (l : I (distCode R s x p q) n.val σ f) : R5TruthLogic.Law (inL V) n.val f := by
  obtain ⟨g,r,ig,ir,fg⟩ := u.imp l
  obtain ⟨e,a,ie,ia,re⟩ := u.imp ir
  obtain ⟨z,iz,y,t,gy,yt,_,tz⟩ := u.gen s ig
  obtain ⟨b,c,ib,ic,zb⟩ := u.imp iz
  obtain ⟨b',eb,ib'⟩ := u.bind s ie
  obtain rfl := u.single ib ib'
  have shift := sh i s x p q o free n σ a c ia ic
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  have sc := shift_ren L.H.innerCore (u.well ia) (u.well ic) shift
  exact ⟨_,b,a,c,none,e,z,g,r,u.well ib,sc,zb,⟨y,t,gy,⟨succ R n,t,yt,rfl⟩,tz⟩,
    ⟨succ R n,b,eb,rfl⟩,re,fg⟩

end
end R5TranslateRows
