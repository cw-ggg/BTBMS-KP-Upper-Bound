import R5TranslateMatrixCode
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5TranslateMatrix
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5TranslateVerified
open R5TranslatePool (AtomRule Diagram Maps Bundle recover small)
open R5TranslateNumber (State Call Room Tracks Reads Tags Form MatrixRead)
open Raw (PR PRPred)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
    {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)

variable {R J} {D : AtomRule (inL V)} (Q : Diagram R D) (T : Tables R)
    {k z n i : N L} {σ ρ : Env L} {A B v f u : Obj V}

def View (J : F.Context G) (k z A v f : Obj V) :=
  Graph.Entry (inL V) Q.r z k ∧ Mem (inL V) z T.checks ∧
  Mem (inL V) A L.c ∧ Mem (inL V) v F.d ∧ Sub (inL V) J.v v ∧
  ∃ o, Mem (inL V) o L.H.natural ∧ Graph.Entry (inL V) T.output z o ∧
    Mem (inL V) o T.validCodes ∧ ∃ n, Mem (inL V) n L.H.natural ∧
    R5AdmissibleSemantics.Fits (inL V) F.c v n ∧
    ∃ B, Mem (inL V) B L.c ∧ Bundle Q.P Q.g o n A B f

def Live (J : F.Context G) (k z : N L) (A v f : Obj V) (ρ : Env L) :=
  R.right z = k ∧ ∃ (n : N L), ∃ σ B, State R J (bound R z) (limit R z) (ctx R z) k n σ ρ v ∧
    Maps L n.val A B σ ∧ (∃ x, Syntax R x (result R z)) ∧ Q.At (result R z) n.val A B f

theorem view_iff : View Q T J k.val z.val A v f ↔ ∃ ρ, Live Q J k z A v f ρ := by
  constructor
  · rintro ⟨e,c,a,m,s,o,mo,g,h,n,mn,l,B,b,t,u,w⟩
    obtain rfl := (Q.right z k).mp e
    have eq := (T.produced z ⟨o,mo⟩).mp g
    have e' : o = (result R z).val := congrArg Subtype.val eq
    subst o
    obtain ⟨x,i⟩ := recover L a t
    obtain ⟨y,j⟩ := recover L b u
    let σ : Env L := fun r => if r then y else x
    have p : Maps L n A B σ := ⟨fun r d => L.H.same_numbers.2 r d _ mn,i,j⟩
    obtain ⟨d,r⟩ := ready_iff.mp ((T.checked _).mp c)
    choose ρ val using fun r i => l.1 _ (p.slot false (dst R r (ctx R z) i))
    refine ⟨ρ,rfl,⟨n,mn⟩,σ,B,⟨d,r,fun j i _ => (val j i).2,m,s,?_⟩,p,(T.valid _).mp h,w⟩
    exact (R5AdmissibleSemantics.fits_iff F.row m).mp l
  rintro ⟨ρ,rfl,n,σ,B,t,p,h,w⟩
  exact ⟨(Q.right _ _).mpr rfl,(T.checked _).mpr (ready_iff.mpr ⟨t.toCall,t.room⟩),p.fst.mem,
    t.mv,t.sub,_,(result R z).property,(T.produced _ _).mpr rfl,(T.valid _).mpr h,_,n.property,
    (R5AdmissibleSemantics.fits_iff F.row t.mv).mpr t.len,B,p.snd.mem,
    p.fst.total p.fin,p.snd.total p.fin,w⟩

def Value (s : Bool) (z A v i u : Obj V) :=
  ∃ w, Mem (inL V) w L.H.natural ∧ Graph.Entry (inL V) Q.l w z ∧
    Graph.Entry (inL V) Q.r w i ∧ Mem (inL V) w T.names ∧
    ∃ j, Mem (inL V) j L.H.natural ∧ Graph.Entry (inL V) (T.slots s) w j ∧
    ∃ t, Mem (inL V) t L.H.natural ∧ Graph.Entry (inL V) A j t ∧ Graph.Entry (inL V) v t u

theorem value_iff (s : Bool) (a : Live Q J k z A v f ρ) :
    Value Q T s z.val A v i.val u ↔ i < bound R z ∧ u=ρ s i := by
  obtain ⟨_,n,σ,B,t,p,_⟩ := a
  constructor
  · rintro ⟨w,m,h,l,c,j,mj,r,y,my,g,e⟩
    let q : N L := ⟨w,m⟩
    have hz := (Q.left q z).mp h
    have hi := (Q.right q i).mp l
    have b := (T.covered q).mp c
    have d := (T.address s q ⟨j,mj⟩).mp r
    have eq := (p.fst.entry ⟨j,mj⟩ y my).mp g
    rw [d] at eq
    unfold destAt at eq
    rw [← hz,← hi] at eq b
    exact ⟨b,t.len.single e (eq.symm ▸ t.track s _ b)⟩
  rintro ⟨b,rfl⟩
  let w := R.pair z i
  have l := R.left_pair z i
  have r := R.right_pair z i
  refine ⟨_,w.property,(Q.left _ _).mpr l.symm,(Q.right _ _).mpr r.symm,
    (T.covered _).mpr ?_,_,(destAt R s w).property,(T.address _ _ _).mpr rfl,_,
    small L p.fin (p.fst.slot _),p.fst.get p.fin _,?_⟩
  · rwa [l,r]
  simp only [destAt,w,l,r]
  exact t.track _ _ b

end
end R5TranslateMatrix
