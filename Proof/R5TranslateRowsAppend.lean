import R5TranslateRowsPlace

/-! 向原内部带逐行追加。分离时截断旧图，避免放大池之后读出旧图域外的项。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TranslateRows
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef
open Parse Truth R5AdmissibleSemantics
variable {U : Type} [Nonempty U] {V : Relation U} (H : Core V)
    {P Q : Tape U} {A B : U → U → Prop} {i n m f g q t : U}

def Adds (V : Relation U) (w : U) (P Q : Tape U) (n f : U) :=
  Check.Succ V P.length Q.length ∧ ∀ j a b,
    Q.At V w j a b ↔ P.At V w j a b ∨ j = P.length ∧ a = n ∧ b = f

theorem extend (len : Mem V P.length H.omega) (mn : Mem V n H.omega) (f : U) :
    ∃ Q, Adds V H.omega P Q n f := by
  obtain ⟨s,next,_⟩ := kp_finite_succ H (n:=P.length) (fun a h => H.least.2 a h _ len)
  obtain ⟨d,pool⟩ := H.kp.adjoin P.pool f
  let ar := fun i a => (Mem V i P.length ∧ Graph.Entry V P.arity i a) ∨ i = P.length ∧ a = n
  let ln := fun i b => (Mem V i P.length ∧ Mem V b P.pool ∧ Graph.Entry V P.lines i b) ∨
    i = P.length ∧ b = f
  obtain ⟨a,ha⟩ := H.kp.relation s H.omega (R:=ar) (D1.bounded (by unfold ar; kp_form))
  obtain ⟨b,hb⟩ := H.kp.relation s d (R:=ln) (D1.bounded (by unfold ln; kp_form))
  have irr : ∀ x, ¬Mem V x x := H.kp.induction (.small (by kp_form))
    (fun x ih m => ih x m m)
  refine ⟨⟨d,a,b,s⟩,next,fun j u v => ?_⟩
  constructor
  · rintro ⟨_,mu,_,ea,eb⟩
    rcases ((ha _ _).mp ea).2.2 with ⟨h,r⟩|⟨rfl,rfl⟩ <;>
      rcases ((hb _ _).mp eb).2.2 with ⟨h',l,t⟩|⟨e,rfl⟩
    · exact .inl ⟨h,mu,l,r,t⟩
    · exact (irr _ (e ▸ h)).elim
    · exact (irr _ h').elim
    exact .inr ⟨rfl,rfl,rfl⟩
  rintro (⟨h,y,z,r,t⟩|⟨rfl,rfl,rfl⟩)
  · have hs := (next _).mpr (.inl h)
    have hd := (pool _).mpr (.inl z)
    exact ⟨hs,y,hd,(ha _ _).mpr ⟨hs,y,.inl ⟨h,r⟩⟩,(hb _ _).mpr ⟨hs,hd,.inl ⟨h,z,t⟩⟩⟩
  have hs := (next _).mpr (.inr rfl)
  have hd := (pool _).mpr (.inr rfl)
  exact ⟨hs,mn,hd,(ha _ _).mpr ⟨hs,mn,.inr ⟨rfl,rfl⟩⟩,(hb _ _).mpr ⟨hs,hd,.inr ⟨rfl,rfl⟩⟩⟩

variable {H} {w : U}

omit [Nonempty U] in
theorem Adds.old (e : Adds V w P Q n f) (l : P.At V w i m g) : Q.At V w i m g :=
  (e.2 _ _ _).mpr (.inl l)

omit [Nonempty U] in
theorem Adds.last (e : Adds V w P Q n f) : Q.At V w P.length n f :=
  (e.2 _ _ _).mpr (.inr ⟨rfl,rfl,rfl⟩)

omit [Nonempty U] in
theorem change_leaves (ok : P.Checked V w A) (inc : ∀ n f, A n f → B n f) : P.Checked V w B := by
  refine ⟨ok.1,fun j a b e => ?_⟩
  obtain ⟨h,r⟩ := ok.2 j a b e
  exact ⟨h,r.imp_right (Or.imp_left (inc _ _))⟩

def Step (V : Relation U) (w : U) (P : Tape U) (A : U → U → Prop) (n f : U) :=
  A n f ∨ (∃ i j g t, P.At V w i n g ∧ P.At V w j n t ∧ Imp V n t g f) ∨
    (∃ i m g, P.At V w i m g ∧ Gen V n f m g)

omit [Nonempty U] in
theorem Adds.checked (e : Adds V H.omega P Q n f) (ok : P.Checked V H.omega A)
    (wf : Well V f n) (step : Step V H.omega P A n f) : Q.Checked V H.omega A := by
  have prev {i m g} (t : P.At V H.omega i m g) : Q.Prior V H.omega P.length m g :=
    ⟨i,t.1,e.old t⟩
  have keep {i m g} (t : P.Prior V H.omega i m g) : Q.Prior V H.omega i m g := by
    obtain ⟨j,r,h⟩ := t
    exact ⟨j,r,e.old h⟩
  obtain ⟨v,hv,h⟩ := H.least.1.2 _ ok.1
  have eq : v = Q.length := H.ext _ _ (fun z => (h z).trans (e.1 z).symm)
  refine ⟨eq ▸ hv,fun j a b l => ?_⟩
  rcases (e.2 _ _ _).mp l with v|⟨rfl,rfl,rfl⟩
  · obtain ⟨h,r⟩ := ok.2 j a b v
    refine ⟨h,r.imp_right (Or.imp_right ?_)⟩
    rintro (⟨x,y,m,p,z⟩|⟨x,y,m,z⟩)
    · exact .inl ⟨x,y,keep m,keep p,z⟩
    exact .inr ⟨x,y,keep m,z⟩
  refine ⟨wf,.inr ?_⟩
  rcases step with u|⟨_,_,x,y,h,k,z⟩|⟨_,x,y,h,z⟩
  · exact .inl u
  · exact .inr (.inl ⟨x,y,prev h,prev k,z⟩)
  exact .inr (.inr ⟨x,y,prev h,z⟩)

end R5TranslateRows
