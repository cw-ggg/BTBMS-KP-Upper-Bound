import R5TranslateSortsRows

/-! 同一个通过头、边图、前缀、槽图和末式。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5TranslateSorts
open OneY.PairPTO.ACA
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open R5UpperTranslation R5UpperKB R5AdmissibleModel
open R5TranslateSymbols R5TranslateImp R5TranslatePool
open R5TranslateRows (Axioms ValidAt cap width)
open R5TranslateProgram (I DiagramFor Terminal LeavesAt)
open R5TranslateVerified (meet)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} [LinearOrder (N L)]
    [_root_.Zero (N L)] (R : RawModel (E L)) {F : R5UpperTruth.Frame L} {G : L.M}
    (J : F.Context G) {A : AtomRule (inL V)} {d h : N L}

/-- 任意后续合并仍使用 P 的实际燃料图。 -/
theorem combined (C : Machine.Parts R5UpperChecker.checker) (h : N L) :
    (∀ i j, standard (indexOf (meet B C).head.code) i j ↔ R5UpperChecker.checker.verify i j) ∧
    (Accepted L (meet B C) h ↔ (Accepted L P h ∧ Tests R h) ∧ Accepted L C h) ∧
    Correct R (R5TruthArithmetic.fuel (meet B C)) ∧
    ∀ x y t, Machine.Cert R (meet B C) h x y t ↔ Record L P h x y t := by
  refine ⟨?_,joint R C h,correct_P R,fun _ _ _ => R5TranslateSymbols.cert_iff R _ _ _⟩
  intro i j
  rw [Machine.std_test,R5AdmissibleRoot.accepts,Nat.unpair_pair]

/-- 也可对已备妥的任意图直接使用，不重复选择前缀或规则。 -/
theorem direct (Q : DiagramFor J R A h d) (one : Single A)
    (s : Shared J (tests fuel d (R.right (R.right h))))
    (g : Graphs J (tests fuel d (R.right (R.right h)))) : ValidAt J (Lines J Q) := by
  obtain ⟨T,r⟩ := Q.project
  have c := compatible R J (faithful R) s
  exact valid (decodeFor J R A one c Q r) c g

structure Result (A : AtomRule (inL V)) (h : N L) (b : Bool) (d : N L)
    (Q : DiagramFor J R A h d) (T S q f : Obj V) : Prop where
  accepted : Accepted L B h
  terminal : Terminal J R A h b d Q T S q f
  classified : Tests R h
  sound : ValidAt J (Lines J Q)
  copies : Copies J Q h S
  reduce : LeavesAt J Q h ↔ ∃ a, Open J Q h (cap R h (width J R)) a ∧ ValidAt J a
  use : ∀ C a, Open J Q h C a → ValidAt J a →
    Axioms R h C (I J Q) (fun m f => J.Leaf m f ∨ Lines J Q m f ∨ a m f) ∧
    ValidAt J (fun m f => Lines J Q m f ∨ a m f)

theorem result (ok : Accepted L B h) {b : Bool} {Q : DiagramFor J R A h d} {T S q f : Obj V}
    (z : Terminal J R A h b d Q T S q f) : Result R J A h b d Q T S q f := by
  have v := valid z.original.decoder z.original.agreed z.original.graphs
  have a := ((passes R h).mp ok).2
  exact ⟨ok,z,a,v,copies z,leaves_iff a v,fun _ _ => assemble a v⟩

theorem prepare (ok : Accepted L B h) (edges : Edges B h G) :
    ∃ K : F.Context G, Sub (inL V) J.v K.v ∧ (∀ i, i < 8 → K.σ i = J.σ i) ∧
      ∃ b d, ∀ A : AtomRule (inL V), Single A → Supplies A K.n L →
      ∃ Q : DiagramFor K R A h d, ∃ T S q f, Result R K A h b d Q T S q f := by
  obtain ⟨K,l,_,_,_,r,b,d,_,_,_,_,_,make⟩ :=
    R5TranslateProgram.terminal J R ((passes R h).mp ok).1 edges
  refine ⟨K,l,r,b,d,?_⟩
  intro A one all
  obtain ⟨Q,T,S,q,f,t⟩ := make A one all
  exact ⟨Q,T,S,q,f,result R K ok t⟩

/-- 目录外填充取等式。六叶的可靠性与此选择无关。 -/
theorem actual (F : R5UpperTruth.Frame L) (ok : Accepted L B h) :
    ∃ G : L.M, Edges P h G ∧ (∀ x y : N L, Graph.Entry (inL V) G.val x.val y.val ↔
      ∃ t, Machine.Cert R B h x y t) ∧
      ∃ K : F.Context G, ∃ b d, ∃ Q : DiagramFor K R (equality L) h d,
        ∃ T S q f, Result R K (equality L) h b d Q T S q f := by
  obtain ⟨G,e⟩ := graph_record P L F h
  obtain ⟨J⟩ := F.context G
  obtain ⟨K,_,_,b,d,w⟩ := prepare R J ok e
  refine ⟨G,e,?_,K,b,d,w _ (eq_one L) (eq_total L _)⟩
  exact fun x y => (e x y).trans (exists_congr fun t => (R5TranslateSymbols.cert_iff R x y t).symm)

end
end R5TranslateSorts
