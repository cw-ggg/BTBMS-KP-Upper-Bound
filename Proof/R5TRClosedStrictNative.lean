import R5TRClosedChildPhysical
import R5TRPriceDrop
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosedStrict
open BTBMS BTBMS.Scan BTBMS.Closure R5KRank R5WBodies
open R5TRTrack R5TRPrice R5TRAlignment R5TRRegistration R5TRClosedChild
open R4Validity (enc)
open scoped R5WCode
noncomputable section
variable {E : Forest} {a t b : Addr}

theorem upOfFather (h : father (enc E) b = some a) :
    up E (address b) = some (address a) := by
  obtain ⟨e,slotEq,res⟩ := Option.bind_eq_some_iff.mp h
  rw [slot_enc,Option.map_eq_some_iff] at slotEq
  obtain ⟨⟨p,H⟩,read,rfl⟩ := slotEq
  rw [up,parents_getElem?,read,Option.map_some,Option.bind_some]
  exact R5TRNest.res.mp res

theorem under (h : Above (enc E) b a) : Under E (address a) (address b) := by
  induction h with
  | refl => exact .refl
  | tail _ edge ih => exact Relation.ReflTransGen.tail ih (upOfFather edge)

/-- A slot of any rank gives a strict descent from the original root, even
when the column at the previous log position is open. -/
theorem physical {j : ℕ} {H : TBMS.Native.Expr} (std : IsStd E) (ht : Above (enc E) t a)
    (e : slot (enc E) (b,j) = some (number t + 1,H)) (r : resolve b (number t) = some t) :
    Above (enc E) b a ∧ (R5TRNest.answer (enc E) a = none → R5TRNest.answer (enc E) b = none →
      Before U (R5TRClosed.key U (Encodable.encode (enc E)) (Encodable.encode b))
        (R5TRClosed.key U (Encodable.encode (enc E)) (Encodable.encode a))) := by
  have src := std_inL std
  have p : (parents E (address b))[j]? = some (number t) := by
    rw [parents_getElem?]
    rw [slot_enc,Option.map_eq_some_iff] at e
    obtain ⟨⟨q,Y⟩,g,w⟩ := e
    change (q+1,enc Y) = _ at w
    cases w
    rw [g]; rfl
  obtain ⟨d,g,h⟩ := along src p
  rw [R5TRNest.res.mp r] at g
  have eq := congrArg tuple (Option.some.inj g)
  change t = d at eq
  subst d
  have ab := h.trans ht
  refine ⟨ab,?_⟩
  intro za zb
  have lt : (address a).num 0 < (address b).num 0 :=
    (aboveLe ht).trans_lt (ColAddr.resolve_lt (R5TRNest.res.mp r))
  have ne : address b ≠ address a := fun eq => lt.ne' (congrArg (ColAddr.num 0) eq)
  have mb := mem_colAddrs_of_parents p
  have below := under ab
  have ma := (Tree.mem_colAddrs_iff ..).mpr
    (onStack_colAt ((Tree.mem_colAddrs_iff ..).mp mb) (below.visible.resolve_left ne))
  have ca := closed_out za
  have cb := closed_out zb
  exact (before_iff src src mb ma cb ca).mpr (closed_descendant std ma ca cb below ne).1
end
end R5TRClosedStrict
