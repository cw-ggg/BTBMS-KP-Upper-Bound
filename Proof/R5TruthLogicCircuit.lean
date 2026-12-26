import R5TruthLogicTable

/-! 用内部行号而非目标式码索引命题真值表。允许翻译把不同行合并为同一目标式。 -/
set_option autoImplicit false
namespace R5TruthLogic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second BoundedDef Parse Truth R5AdmissibleSemantics
variable {U : Type} {V : Relation U} {n b f k r neg both pool : U}

def Wire (V : Relation U) (both i j l : U) := ∃ z, Graph.Entry V both i z ∧ Graph.Pair V z j l

def Maps (V : Relation U) (pool r i p : U) := Mem V p pool ∧ Graph.Entry V r i p

/-- b 是源行号集，r 是式码翻译，neg、both 指示命题联结词的入边。 -/
structure Circuit (V : Relation U) (n b pool r neg both : U) : Prop where
  well : ∀ p, Mem V p pool → Well V p n
  single : ∀ i, Mem V i b → ∀ p q, Maps V pool r i p → Maps V pool r i q → p=q
  inv : ∀ i, Mem V i b → ∀ j, Mem V j b → Graph.Entry V neg i j →
    ∃ p q, Maps V pool r i p ∧ Maps V pool r j q ∧ Node V p n 2 q
  meet : ∀ i, Mem V i b → ∀ j, Mem V j b → ∀ l, Mem V l b → Wire V both i j l →
    ∃ p q u, Maps V pool r i p ∧ Maps V pool r j q ∧ Maps V pool r l u ∧ AndAt V n p q u

def Bits (V : Relation U) (b neg both s : U) :=
  (∀ i, Mem V i b → ∀ j, Mem V j b → Graph.Entry V neg i j → (Mem V i s ↔ ¬Mem V j s)) ∧
  (∀ i, Mem V i b → ∀ j, Mem V j b → ∀ l, Mem V l b → Wire V both i j l →
    (Mem V i s ↔ Mem V j s ∧ Mem V l s))

theorem Circuit.taut (H : Core V) (c : Circuit V n b pool r neg both) (mk : Mem V k b)
    (out : Maps V pool r k f) (check : ∀ s, Sub V s b → Bits V b neg both s → Mem V k s) :
    Taut V n f := by
  refine ⟨pool,out.1,c.well,?_⟩
  intro u _ bu
  obtain ⟨s,t⟩ := H.kp.separate b (P:=fun i => ∃ p, Mem V p pool ∧ Graph.Entry V r i p ∧ Mem V p u)
    (by kp_form; exact ident.fst id)
  have val {i p} (mi : Mem V i b) (m : Maps V pool r i p) : Mem V i s ↔ Mem V p u := by
    rw [t]
    constructor
    · rintro ⟨_,q,a,h,z⟩
      exact c.single i mi q p ⟨a,h⟩ m ▸ z
    exact fun h => ⟨mi,p,m.1,m.2,h⟩
  apply (val mk out).mp
  apply check s (fun _ h => ((t _).mp h).1)
  constructor
  · intro i mi j mj w
    obtain ⟨p,q,e,h,z⟩ := c.inv _ mi _ mj w
    rw [val mi e,val mj h]
    exact bu.1 p e.1 q h.1 z
  intro i mi j mj l ml w
  obtain ⟨p,q,y,e,h,d,z,a,g⟩ := c.meet _ mi _ mj _ ml w
  rw [val mi e,val mj h,val ml d]
  exact bu.2 p e.1 q h.1 y d.1 z a g

end R5TruthLogic
