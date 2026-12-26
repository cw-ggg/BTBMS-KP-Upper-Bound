import R5TRHigherStep
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRHigher
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres
noncomputable section
variable {M : Model} {G : Ground M}

variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {f : Frame path R} {B : Table G} {C : Run G} {n : ℕ}
  {D : Frozen G} {A : Axis M} {s t x y b : M.R}
namespace Run
structure Sheet (R : RawModel M.pred) (B : Table G) (C : Run G) (s : M.R) : Prop where
  support : ∀ x, C.X B s x → B.tie.has x
  tag : ∀ x b, C.X B s x → (G.edge (C.labels s) x b ↔ B.tag R x (C.cut s x) b)
  total : ∀ x, C.X B s x → ∃ b, B.names.has b ∧ G.edge (C.labels s) x b
  full : ∀ x b, ((C.full s).row b).has x ↔ C.X B s x ∧ G.edge (C.labels s) x b
  cmp : ∀ x y b, ((C.full s).row b).lt x y ↔ B.lt x (C.cut s x) y (C.cut s y)
  trans : ∀ b x y z, let E := (C.full s).row b
                     E.has x → E.has y → E.has z → E.lt x y → E.lt y z → E.lt x z
  retained : C.fibres.row s = (C.full s).row B.α
  selected : ∀ x, G.edge C.selected s x → C.X B s x
  union : ∀ u, Fusion.pick B.tie C.fibres s u → ∀ i, G.edge C.selected s (G.col u i)

def Sender (B : Table G) (C : Run G) (s x b : M.R) :=
  let E := (C.full s).row b
  (¬Bad G E) ∨ ∃ u i, Chosen G B.tie E u ∧ E.lt x (G.col u i) ∧ B.tie.lt x (G.col u i)

structure Book (f : Frame path R) (B : Table G) (C : Run G) (D : Frozen G) (A : Axis M)
    (n : ℕ) : Prop extends Clock C B R n where
  base : Table.Book f B
  lex : Lex f B C D
  ink : ∃ decode height, Ink R B C D A decode height
  sheet : ∀ s, C.axis.has s → Sheet R B C s
  startSel : ∀ x, G.edge C.selected C.init x ↔ G.edge B.selected (last G) x
  sender : ∀ s t z b, C.axis.has s → C.Prev t s → (C.fibres.row t).has z →
    G.edge (C.labels s) z b → B.names.lt b B.α → Sender B C s z b
variable (h : Book f B C D A n)
include h

theorem mem (hs : C.axis.has s) (v : (C.fibres.row s).has x) :
    C.X B s x ∧ B.tag R x (C.cut s x) B.α := by
  have a := h.sheet _ hs
  rw [a.retained,a.full] at v
  exact ⟨v.1,(a.tag _ _ v.1).mp v.2⟩

theorem stay (p : C.Prev t s) {u : M.R} (g : Fusion.pick B.tie C.fibres t u) (i : M.N) :
    C.X B s (G.col u i) := by
  have a := h.sheet _ p.1
  have z := a.union u g i
  have v := a.selected _ z
  refine ⟨v.1,fun r hr e => ?_⟩
  rcases p.2.2 _ hr e with rfl|l
  · exact z
  exact v.2 r hr l

theorem transfer (facts : Facts M) (hs : C.axis.has s) (p : C.Prev t s)
    {u : M.R} (g : Fusion.pick B.tie C.fibres t u) :
    let E := C.fibres.row s
    Stream G E.has E.lt u := by
  obtain ⟨_,_,ink⟩ := h.ink
  let z := G.col u
  have a := h.sheet _ p.1
  have v := h.sheet _ hs
  have old (i) := mem h p.1 (g.1.1 i)
  have carrier (i) := stay h p g i
  have newTag (i b) (r : G.edge (C.labels s) (z i) b) :
      B.tag R (z i) (C.cut s (z i)) b := (v.tag _ _ (carrier i)).mp r
  have cmp (i) : B.lt (z (G.succ i)) (C.cut s (z (G.succ i))) (z i) (C.cut s (z i)) := by
    have l := g.1.2 i
    rw [a.retained,a.cmp] at l
    obtain ⟨c,_,q⟩ := v.total _ (carrier (G.succ i))
    exact compareStep h.toClock h.lex h.base.toLetters ink facts hs p
      (carrier i) (old i).1 (carrier _) (old _).1 (old i).2 (old _).2 (newTag _ c q) l
  have no := noExit h.base.names h.base.tie (C.full s)
    (fun b _ x dx => v.support _ ((v.full x b).mp dx).1) (u:=u) h.base.named (C.labels s)
    (by
      intro i
      obtain ⟨b,o,r⟩ := v.total _ (carrier i)
      exact ⟨b,o,r,nonincrease h.toClock h.lex h.base.toLetters facts hs p (carrier i)
        (old i).1 (old i).2 (newTag _ b r)⟩)
    (by
      intro i b c o r k q
      rcases h.base.names.order.tri _ _ r o with l|l|l
      · exact .inr l
      · exact .inl l
      exact (h.base.asymm _ _ _ _ (carrier _).1.1 (carrier i).1.1 (cmp i)
        (h.base.priority _ _ _ _ _ _ (carrier i).1.1 (carrier _).1.1 (newTag _ b k) (newTag _ c q) l)).elim)
    (fun i b _ _ _ => (v.cmp _ _ b).mpr (cmp i))
    (by
      intro i b _ k l
      have a' := (v.full _ b).mpr ⟨carrier i,k⟩
      rcases h.sender _ _ _ _ hs p (g.1.1 i) k l with good | ⟨w,j,k,c,r⟩
      · exact ⟨a',fun ⟨q,o,_⟩ => good ⟨q,o⟩⟩
      exact cheaper k a' c r (v.trans b))
  dsimp only
  rw [v.retained]
  exact ⟨fun i => (v.full _ _).mpr ⟨carrier i,no i⟩,fun i => (v.cmp _ _ _).mpr (cmp i)⟩
end Run
end
end R5TRHigher
