import R5TranslateSymbolsMerge
import R5TranslateSymbolsCorrect

/-! 从同一前缀生成有界原子规则。原始位置的原子可以从按号译本中读回。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5TranslateSymbols
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateEnd R5TranslateImp R5TranslatePool
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef Parse
open R5AdmissibleModel
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)

variable [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
    (A : AtomRule (inL V)) {d e : N L}

def ruleFor (d e : N L) := merge (catalogue J) (env R d e) A

theorem supplyFor (d e : N L) : Supply (ruleFor J R A d e) (R5TranslateImp.Atom J) J.n
    (env R d e) := chosen ((catalogue J).supply_env R d e)

theorem totalFor (r : Supplies A J.n L) (d e : N L) : Supplies (ruleFor J R A d e) J.n L :=
  merge_total ((catalogue J).supply_env R d e) r

theorem oneFor (a : Single A) (h : Compatible R J d e) : Single (ruleFor J R A d e) := by
  refine merge_single ?_ a
  rintro n x i j f g ⟨k,_,rfl,_,b⟩ ⟨l,_,q,_,t⟩
  obtain ⟨p,s⟩ := h k l (Subtype.ext q)
  change R5UpperTruth.Build _ _ (args J.σ k _ _) (relation k) _ at b
  rw [p,s] at b
  exact build_single L.H.innerCore b t

theorem recover_atom (h : Compatible R J d e) {k : ℕ} {n i j f : Obj V}
    (a : (ruleFor J R A d e).read n (env R d e k).val i j f) : R5TranslateImp.Atom J n k i j f := by
  have v : Named (env R d e) 9 (env R d e k).val := by
    by_cases b : k≤9
    · exact ⟨k,b,rfl⟩
    obtain ⟨l,rfl⟩ : ∃l, k=l+9 := ⟨k-9,by omega⟩
    exact ⟨9,le_rfl,congrArg Subtype.val (env_bound R d e l)⟩
  obtain ⟨l,_,q,_,t⟩ := (on_named (C:=catalogue J) (D:=A) v).mp a
  obtain ⟨p,s⟩ := h k l (Subtype.ext q)
  rw [R5TranslateImp.Atom,p,s]; exact t

theorem decodeFor (a : Single A) (h : Compatible R J d e) (Q : Diagram R (ruleFor J R A d e))
    {T : Obj V} (r : Q.Reads T) : R5TranslateRows.Decoder R Q.d T Q.I := by
  refine R5TranslateRows.Decoder.of_layout Q.layout r (fun p => p.1) ?_
  intro _ _ _ _ _ v w
  obtain ⟨_,y⟩ := v.1
  exact Q.unique (oneFor J R A a h) y v w

end
end R5TranslateSymbols
