import R5TranslateEndFinite

/-! 任意稳定语法池上的实际末式副本，同时给同一图 G 和同一前缀 J 的守卫消去。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5TranslateEnd
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy.ThreeSort.Arithmetic
open R5UpperTranslation R5UpperKB R5TranslatePool
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {D : AtomRule (inL V)} (P : Diagram R D) {F : R5UpperTruth.Frame L} {G : L.M}
    (J : F.Context G) {h : N L} {A : PositionAtom V} {T : Obj V}

theorem copy_of_code (ok : Strict R h) (r : P.Reads T) {b : Bool} {d : N L}
    (m : R.left (R.right h) = Tag R b d)
    (c : lastProg.val R (R.right h) = source R b d (R.right (R.right h)))
    (s : Supply D A J.n (env R d (R.right (R.right h)))) :
    ∃ f, Copy R J h P.d T P.I A b d f := by
  obtain ⟨x,w⟩ := last_syntax R ok.1
  rw [c] at w
  have a := start R J
  obtain ⟨v,t⟩ := Maps.constant L a.1 (v:=J.n) (a.2 false h)
  have sub : Sub (inL V) J.n (size R J).val := fun _ l => (successor R J _).mpr (.inl l)
  obtain ⟨f,y,l⟩ := fill P s _ (first (template b)) w sub t
  have i : P.I (lastProg.val R (R.right h)) (size R J).val (initial J) f := by
    rw [c]; exact ⟨⟨x,w⟩,v,v,t,y⟩
  have e := (r _ _ _).mpr ⟨_,i⟩
  refine ⟨f,m,c,ok.1.last R,final_occurs R ok.1,?_,i,P.layout.well i,l,e.1,e.2⟩
  rw [c]
  exact rule R ok.1 ((ok.1.last R).trans c)

theorem at_pool (ok : Strict R h) (r : P.Reads T)
    (s : ∀ b d, R.left (R.right h) = Tag R b d →
      Supply D A J.n (env R d (R.right (R.right h)))) :
    ∃ b d f, Copy R J h P.d T P.I A b d f := by
  obtain ⟨b,d,m,c⟩ := split_head R ok
  obtain ⟨f,e⟩ := copy_of_code P J ok r m c (s b d m)
  exact ⟨b,d,f,e⟩

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem collision {u : ℕ → N L} {base n i j : Obj V} {k l : ℕ}
    (s : Supply D A base u) (one : Single D) (e : u k = u l)
    (v : FiniteOrd (inL V) n) (sub : Sub (inL V) base n)
    (mi : Mem (inL V) i n) (mj : Mem (inL V) j n) :
    ∃ f, A n k i j f ∧ A n l i j f := by
  obtain ⟨f,_,a,t⟩ := s k n i j v sub mi mj
  obtain ⟨g,_,b,y⟩ := s l n i j v sub mi mj
  rw [e] at a
  exact ⟨f,t,(one a b).symm ▸ y⟩

theorem collide_fst (e : N L) :
    env R (num R Raw.fstIndex) e 5 = env R (num R Raw.fstIndex) e 7 ∧
    env R e (num R Raw.fstIndex) 6 = env R e (num R Raw.fstIndex) 7 := ⟨rfl,rfl⟩

theorem terminal (ok : Accepted L B h) (g : ReadsEdges h G)
    (s : ∀ b d, R.left (R.right h) = Tag R b d →
      Supply D A J.n (env R d (R.right (R.right h)))) :
    ∃ T, P.Reads T ∧ ∃ b d q f, Copy R J h P.d T P.I A b d q ∧
      J.End f ∧ Well (inL V) f J.n ∧
      (∀ x y : N L, Graph.Entry (inL V) (J.ρ 4).val x.val y.val ↔
        restrict b d (R.right (R.right h)) x y) ∧
      (∃ z : F.C, Common F z.val ∧
        ((liftFormula (template b)).Real (onC F (dict d (R.right (R.right h))))
        (fun _ => True) (fun _ => z) (fun _ _ => False) ↔ Graph.Entry (inL V) F.t f J.v)) := by
  obtain ⟨T,r⟩ := P.project
  obtain ⟨b,d,q,c⟩ := at_pool P J ((accepted R).mp ok) r s
  obtain ⟨f,t,w⟩ := J.has_end
  obtain ⟨z,a⟩ := commonC F
  exact ⟨T,r,b,d,q,f,c,t,w,at_graph R J g c.domain,z,a,guard_end F R J g c.domain t a⟩

/-- 对任意固定的十种句法展开，不用总译码器或投影图作假设。 -/
theorem catalogue_copy (ok : Strict R h) (C : Catalogue L J.n) :
    ∃ b d, ∃ Q : Diagram R (C.rule (env R d (R.right (R.right h)))),
      ∃ T q, Q.Reads T ∧ Copy R J h Q.d T Q.I C.atom b d q := by
  obtain ⟨b,d,m,c⟩ := split_head R ok
  obtain ⟨Q⟩ := R5TranslatePool.graph R (C.rule (env R d (R.right (R.right h))))
  obtain ⟨T,r⟩ := Q.project
  obtain ⟨f,w⟩ := copy_of_code Q J ok r m c (C.supply_env R d _)
  exact ⟨b,d,Q,T,f,r,w⟩

end
end R5TranslateEnd
