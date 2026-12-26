import R5TranslateMatrixStable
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
open R5TranslateRows (Decoder)
open R5TranslateNumber (eqn rel mem nt both Form.Atom)
open R5TranslateEnd (digits)
open R5TranslateSymbols (P)

variable {R J} {D : AtomRule (inL V)} {Q : Diagram R D} {d : Obj V}
    {k y x j p q : N L} (dec : Decoder R Q.d d Q.I) (tags : Tags R J D)

def Covered (J : F.Context G) (R : RawModel (E L)) (D : AtomRule (inL V)) (p : N L) :=
  ∀ k, k ≤ p → R.left k = num R 1 → Form.Atom R J D P (R.left (R.right k))

theorem child_matrix (m : Matrix R y k) (c : Child R k j) (a : Ar R j)
    (h : Free R true y j → Free R true y k) : Matrix R y j := by
  refine ⟨a,mt h m.2.1,m.2.2.1.child R c,fun t u => m.2.2.2 t ?_⟩
  rw [R.s,R.M.lt_next_iff] at u ⊢
  exact u.trans c.1.le

theorem two (a : R.left k = num R 4) : k = Con R (R.left (R.right k)) (R.right (R.right k)) := by
  rw [Con,← a,R.pair_unpair,R.pair_unpair]

theorem pair_of (a : R.left k = num R 0) : k = Eqn R (R.left (R.right k)) (R.right (R.right k)) := by
  rw [Eqn,← a,R.pair_unpair,R.pair_unpair]

theorem rel_of (a : R.left k = num R 1) : k = Rel R (R.left (R.right k))
    (R.left (R.right (R.right k))) (R.right (R.right (R.right k))) := by
  rw [R5TranslateVerified.Rel,← a,R.pair_unpair,R.pair_unpair,R.pair_unpair]

theorem mem_of (a : R.left k = num R 2) :
    k = R5TranslateNumber.member R (R.left (R.right k)) (R.right (R.right k)) := by
  rw [R5TranslateNumber.member,← a,R.pair_unpair,R.pair_unpair]

include dec tags in
theorem step (m : Matrix R y k) (atoms : R.left k = num R 1 → Form.Atom R J D P (R.left (R.right k)))
    (ih : ∀ j, Child R k j → Matrix R y j → Stable Q J y j) : Stable Q J y k := by
  have ar := (m.2.2.2 k (R5TranslateNumber.grow R _) m.2.2.1.1).mp m.1
  have t := m.2.2.1.root R
  rcases ar with a|a|a|⟨a,b⟩|⟨a,b,c⟩|⟨a,b⟩
  · rw [pair_of a]
    exact ⟨_,eqn,fun _ _ h => by simp only [h.1]⟩
  · rw [rel_of a]
    exact ⟨_,rel (P:=P) (atoms a),fun _ _ h => by simp only [h.1]⟩
  · simp [Inspect,a,(digits R).eq_iff] at t
    have u : R.right (R.right k) ≠ y := fun e => m.2.1 (t.2.mpr e.symm)
    rw [mem_of a]
    exact ⟨_,mem tags,fun _ _ h => by simp only [h.1,h.2 _ u]⟩
  · simp [Inspect,a,(digits R).eq_iff] at t
    obtain ⟨_,r,s⟩ := ih _ t.1 (child_matrix m t.1 b t.2.2.mpr)
    have e : k = neg R (R.right k) := by rw [neg,← a,R.pair_unpair]
    rw [e]
    exact ⟨_,nt dec r,fun _ _ h => not_congr (s _ _ h)⟩
  · simp [Inspect,a,(digits R).eq_iff] at t
    obtain ⟨_,r,s⟩ := ih _ t.1 (child_matrix m t.1 b (fun u => t.2.2.2.mpr (.inl u)))
    obtain ⟨_,r',s'⟩ := ih _ t.2.1 (child_matrix m t.2.1 c (fun u => t.2.2.2.mpr (.inr u)))
    rw [two a]
    exact ⟨_,both dec r r',fun _ _ h => and_congr (s _ _ h) (s' _ _ h)⟩
  simp [Inspect,a,(digits R).eq_iff] at t
  obtain ⟨_,r,s⟩ := ih _ t.1 (child_matrix m t.1 b t.2.2.mpr)
  have e : k = ex R 5 (R.left (R.right k)) (R.right (R.right k)) := by
    rw [ex,← a,R.pair_unpair,R.pair_unpair]
  rw [e]
  refine ⟨_,R5TranslateNumber.bind dec tags false (x:=R.left (R.right k)) r,?_⟩
  intro ρ τ h
  refine exists_congr fun t => and_congr_right fun _ => s _ _ ⟨?_,?_⟩
  · intro i; simp only [push,h.1]
  intro i l; simp only [push,h.2 _ l]

end
end R5TranslateMatrix
