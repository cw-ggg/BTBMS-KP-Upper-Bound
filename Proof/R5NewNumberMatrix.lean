import R5NewNumberSet
import R5NewNumberForm
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewNumber
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation
open R5NewClock.Proof R5NewClock.Proof.Pool R5TranslateVerified
open R5TranslateEnd (mark)
variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}
    {D : Basis M} [OrderedBasis D] {W : Scope D} {A : Frame W}
    {B F : Bool → Obj D} {V : Obj D → Obj D → Obj D → Prop} {L : Obj D → Obj D → Prop}
    {g : Obj D} {p q x y k : M.N}

variable {n l e : M.N}

theorem Call.nt (a : Call R n l e (neg R p)) : Call R n l e p ∧
    dep R (neg R p) = dep R p ∧ out R e (neg R p) = neg R (out R e p) := by
  have h := a.node
  simp [Node,neg,R.left_pair,R.right_pair,(numeral_inj R).eq_iff] at h
  obtain ⟨_,s,d,_,o⟩ := h
  have u := (children a.tree).1 (R.left_pair _ _)
  rw [neg,R.right_pair] at u
  exact ⟨a.child u s,d,o⟩

theorem Call.con (a : Call R n l e (Con R p q)) : Call R n l e p ∧ Call R n l e q ∧
    out R e (Con R p q) = Con R (out R e p) (out R e q) := by
  have h := a.node
  simp [Node,Con,R.left_pair,R.right_pair,(numeral_inj R).eq_iff] at h
  obtain ⟨_,s,t,_,_,o⟩ := h
  have j := (children a.tree).2.1 (R.left_pair _ _)
  simp only [Con,R.left_pair,R.right_pair] at j
  exact ⟨a.child j.1 s,a.child j.2 t,o⟩

theorem Call.arr (a : Call R n l e (imp R p q)) : Call R n l e p ∧ Call R n l e q ∧
    out R e (imp R p q) = imp R (out R e p) (out R e q) := by
  obtain ⟨b,_,o⟩ := Call.nt (p:=Con R p (neg R q)) a
  obtain ⟨u,v,m⟩ := b.con
  exact ⟨u,v.nt.1,by erw [o,m,v.nt.2.2]; rfl⟩

def bi (R : RawModel M.pred) (p q : M.N) := Con R (imp R p q) (imp R q p)

theorem Call.bi (a : Call R n l e (R5NewNumber.bi R p q)) : Call R n l e p ∧ Call R n l e q ∧
    out R e (R5NewNumber.bi R p q) = R5NewNumber.bi R (out R e p) (out R e q) := by
  obtain ⟨u,v,m⟩ := Call.con a
  exact ⟨u.arr.1,u.arr.2.1,by erw [m,u.arr.2.2,v.arr.2.2]; rfl⟩

theorem Call.member (a : Call R n l e (memCode R x y)) : x < n ∧ y < n ∧
    out R e (memCode R x y) = Rel R (num R 3) (dst R false e x) (dst R true e y) := by
  have h := a.node
  simp [Node,memCode,R.left_pair,R.right_pair,(numeral_inj R).eq_iff] at h
  exact ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.2⟩

def schema (R : RawModel M.pred) (x y p : M.N) := ex R 6 y (gen R 5 x (bi R (memCode R x y) p))

def guarded (R : RawModel M.pred) (s : Bool) (j p : M.N) :=
  neg R (gen R 5 j (imp R (Rel R (num R (if s then 1 else 0)) j j) (neg R p)))

theorem shell (a : Call R n l e (schema R x y p)) (room : Room R n e (schema R x y p)) :
    ∃ i j e', j ≠ i ∧ Call R n l e' p ∧ Avoid R n y j e' ∧
      out R e (schema R x y p) = guarded R true j (neg R (guarded R false i
        (neg R (bi R (Rel R (num R 3) i j) (out R e' p))))) := by
  let h := bi R (memCode R x y) p
  let f := gen R 5 x h
  let j := fresh R f
  let i := fresh R (neg R h)
  let e₁ := ext R true e y j
  let e₂ := ext R false e₁ x i
  obtain ⟨c,d⟩ := quant_data (s:=true) (x:=y) (p:=f) a
  have m : Call R n l e₁ (neg R (ex R 5 x (neg R h))) := a.child c d.2.2.1
  obtain ⟨u,k,o⟩ := m.nt
  obtain ⟨c',d'⟩ := quant_data (s:=false) u
  have b : Call R n l e₂ (neg R h) := u.child c' d'.2.2.1
  obtain ⟨v,_,z⟩ := b.nt
  obtain ⟨v',r,g'⟩ := Call.bi v
  obtain ⟨s,t,h'⟩ := v'.member
  have ne : j ≠ i := by
    have eq : j = R.S i := by unfold j i fresh; erw [k,d'.1]
    rw [eq]; exact (grow R i).ne'
  have away (s k) (m : k < n) : j ≠ dst R s e k := by
    have l := room s k m
    erw [d.1] at l
    exact l.ne
  refine ⟨i,j,e₂,ne,r,?_,?_⟩
  · intro k mk
    obtain ⟨hit,stay,_,same⟩ := d'.2.1 k mk
    obtain ⟨_,stay',_,same'⟩ := d.2.1 k mk
    constructor
    · by_cases b : k = x
      · erw [(hit b).2]; exact ne
      erw [(stay b).2,same']; exact away _ _ mk
    intro b
    erw [same,(stay' (Ne.symm b)).2]; exact away _ _ mk
  have a' : dst R false e₂ x = i := ((d'.2.1 x s).1 rfl).2
  have b' : dst R true e₂ y = j := by
    erw [(d'.2.1 y t).2.2.2]; exact ((d.2.1 y t).1 rfl).2
  rw [a',b'] at h'
  have eq₁ : out R e (schema R x y p) = guarded R true j (out R e₁ f) := d.2.2.2.2
  have eq₂ : out R e₁ (ex R 5 x (neg R h)) = guarded R false i (out R e₂ (neg R h)) := d'.2.2.2.2
  have eq₃ : out R e₂ h = bi R (Rel R (num R 3) i j) (out R e₂ p) := by rw [← h']; exact g'
  exact eq₁.trans (congrArg (guarded R true j) (o.trans (congrArg (neg R)
    (eq₂.trans (congrArg (guarded R false i) (z.trans (congrArg (neg R) eq₃)))))))

variable (P : Pool W B F) (w : W.has g) (E : Table R A B F g V L) (t : Tags R A B V)
    {v : Obj D} {i j r : M.N}

include E in
theorem read_bi (m : mem v (domain F)) (p q : M.N) :
    Sat D g (bi R p q) v ↔ (Sat D g p v ↔ Sat D g q v) := by
  rw [bi,read_con E m,read_imp E m,read_imp E m]
  exact iff_iff_implies_and_implies.symm

include P w E t

theorem satisfy (mv : mem v (domain F)) (ne : j ≠ i)
    (h : Independent D (domain F) g (change B F) false j r) :
    Sat D g (guarded R true j (neg R (guarded R false i
      (neg R (bi R (Rel R (num R 3) i j) r))))) v := by
  obtain ⟨Z,d⟩ := realize P w t mv ne h
  obtain ⟨b,mb,f,s⟩ := P.write mv (nat_mem D j) (t.real Z)
  refine (read_ex E mv true _ _).mpr ⟨b,mb,f,?_,(E.negation _ _ mb).mpr ?_⟩
  · exact (read_rel P E mb ⟨t.real Z,s⟩ ⟨t.real Z,s⟩ _).mpr ((t.gateX _ (t.real Z)).mpr ⟨_,rfl⟩)
  intro u
  obtain ⟨a,ma,k,m,z⟩ := (read_ex E mb false i _).mp u
  obtain ⟨c,o,l⟩ := P.total ma false (nat_mem D i)
  obtain ⟨n,rfl⟩ := (t.gateN _ o).mp ((read_rel P E ma ⟨o,l⟩ ⟨o,l⟩ _).mp m)
  have s' := (k false _ (nat_mem D j) (fun h => ne (nat_inj D h.2).symm) _ (t.real Z)).mp s
  apply (E.negation _ _ ma).mp z
  apply (read_bi E ma _ _).mpr
  exact (read_rel P E ma ⟨o,l⟩ ⟨t.real Z,s'⟩ _).trans ((t.member n Z).trans (d b mb f a ma k n l))

theorem matrix (b : R5TranslateVerified.Matrix R y p) (link : Linked R (schema R x y p) q) :
    Valid D (domain F) g q := by
  obtain ⟨_,tree,span,forest,addr,_,_,rfl⟩ := link
  have a := Call.mk tree (grow R _) span forest
  obtain ⟨i,j,e',ne,k,h,o⟩ := shell a (by
    intro s z l
    cases s
    · exact above R addr z l
    rw [(addr.2 z l).2.1]; exact (above R addr z l).trans (grow R _))
  have m := stable (y:=y) (j:=j) P w E forest p e' ⟨k.bound,k.span,b.2.2.1,b.1,b.2.1,h⟩
  intro v mv
  apply (read_imp E mv _ _).mpr
  intro _
  rw [o]
  exact satisfy P w E t mv ne m

end R5NewNumber
