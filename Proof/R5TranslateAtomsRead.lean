import R5TranslateAtomsRoute

/-! 实际槽语义。实参可重复，可在数域之外；命中目录时按同一程序号恢复。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateAtoms
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef Parse Truth
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5AdmissibleSemantics
open R5TranslateImp
open R5TranslateSymbols (P fuel)
open R5TranslateRows (add plus_step plus_zero)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)
    [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
open R5TranslatePool (AtomRule entries Diagram names)
open R5TranslateEnd (mark env labels)
open R5TranslateSymbols (Named ruleFor Compatible recover_atom correct_P elsewhere)
open OneY.PairPTO.ACA.Second

def Reads (A : AtomRule (inL V)) (a : N L) (p : Obj V → Obj V → Prop) :=
  ∀ {n i j f v x y}, A.read n a.val i j f → Mem (inL V) v F.d → Sub (inL V) J.v v →
    Graph.OnDomain (inL V) v n → Graph.Entry (inL V) v i x → Graph.Entry (inL V) v j y →
    (Graph.Entry (inL V) F.t f v ↔ p x y)

variable {J R} {r n i x v : Obj V} {b d e k : N L}

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem inside (m : Mem (inL V) v F.d) (l : Graph.OnDomain (inL V) v n)
    (a : Graph.Entry (inL V) v i x) : Mem (inL V) x F.c := by
  obtain ⟨_,u,h⟩ := ((fits_iff F.row m).mpr l).1 _ (l.domain a)
  rwa [l.single a h]

theorem Routing.read (p : Routing J R b r) (l : k<b) : Reads J (entries L r) (mark R k) (Run k) := by
  rintro n i j f v x y ⟨s,_,z,_,t⟩ mv sub len a h
  obtain ⟨s',q,g,w,u⟩ := p.program k l
  obtain rfl := p.one _ _ _ z q
  let X : F.C := ⟨x,R5TranslateAtoms.inside mv len a⟩
  let Y : F.C := ⟨y,R5TranslateAtoms.inside mv len h⟩
  let ρ : ℕ → F.C := fun k => if k=0 then g else if k=1 then X else Y
  have fit : Truth.Match (inL V) F.c v (names s i j) ρ := by
    intro k
    unfold names ρ
    split
    · exact sub.move w
    split
    · exact a
    exact h
  obtain ⟨_,fn,ll,_⟩ := (F.row.1.1 _).mp mv
  obtain rfl := L.H.innerCore.same_length len ll
  have read := R5UpperTruth.interpret L.H.innerCore F.row t fn (fun j => len.domain (fit j))
  refine (read.2 v mv len ρ fit).trans ?_
  rw [EdgeCode.Sat,Graph.entry_real]
  exact (F.passage.entry g X Y).trans (u X Y)

variable {A : AtomRule (inL V)}

theorem catalogue_read (C : Compatible R J d e) (g : Graphs J (tests fuel d e)) (j : ℕ) :
    Reads J (ruleFor J R A d e) (env R d e j) (labels F (tests fuel d e) j) := by
  intro n i m f v x y a mv sub len h w
  exact (atom_iff J g (recover_atom J R A C a) mv sub len
    (x:=⟨x,R5TranslateAtoms.inside mv len h⟩) (y:=⟨y,R5TranslateAtoms.inside mv len w⟩) h w).2

theorem program (C : Compatible R J d e) (g : Graphs J (tests fuel d e))
    (other : ¬Named (env R d e) 9 (mark R k).val → Reads J A (mark R k) (Run k)) :
    Reads J (ruleFor J R A d e) (mark R k) (Run k) := by
  intro n i₀ j₀ f s x₀ y₀ a
  by_cases h : Named (env R d e) 9 (mark R k).val
  · obtain ⟨j,_,u⟩ := h
    have eq : mark R k = env R d e j := Subtype.ext u
    by_cases l : j<5
    · rw [R5TranslateEnd.env,if_pos l] at eq
      exact (small_ne R l k eq.symm).elim
    obtain ⟨i,rfl⟩ : ∃i, j=i+5 := ⟨j-5,by omega⟩
    rw [program_tag] at eq
    have v : k=prog R d e i := by simpa only [mark,R.succ_injective.eq_iff] using eq
    have t : Reads J (ruleFor J R A d e) (env R d e (i+5)) (labels F (tests fuel d e) (i+5)) :=
      catalogue_read C g _
    rw [program_tag,← eq] at t
    have q : labels F (tests fuel d e) (i+5) = Run k := by
      funext x y
      simp only [labels,by_number R (correct_P R),Run,v]
    rw [q] at t
    exact t a
  exact other h ((elsewhere h).mp a)

end
end R5TranslateAtoms
