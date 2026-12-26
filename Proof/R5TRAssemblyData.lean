import R5TRAssemblyHigher
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
namespace R5TRAssembly
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRHigher R5TRBooks
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {W : Window G} {F H L S : M.F} {P : Axis M} {facts : Facts M} {n : ℕ} {q tok : M.R}
namespace Span
variable {a : Start f facts} (r : Span a) (c : Codes G) (α : M.R)
local notation "B" => a.B α
local notation "C" => r.run c α

structure Prefixes (n : ℕ) : Prop where
  stop : ∀ x, r.p.XAt r.top x → r.p.cursor.atCut r.top x = R5TRTerminal.pos R (col f x) (grade G n)
  passed : ∀ s x, r.p.axis.has s → r.p.XAt s x → ∀ j,
    j < r.p.cursor.atCut s x ↔ j < limit R (col f x) ∨
      (limit R (col f x) ≤ j ∧ (C).Stamp B s x j)
  different : ∀ s x, r.p.axis.has s → r.p.XAt s x → ∀ i j,
    limit R (col f x) ≤ i → i < j → j < r.p.cursor.atCut s x → c.word x i ≠ c.word x j

theorem clock (h : r.Prefixes c α n) : (C).Clock B R n :=
  ⟨r.p.paid,r.here,r.first,r.lastAt.mem,r.lastAt.max,r.cursor,
   fun x v => h.stop _ ((r.dom c α _ x).mp v),
   fun _ _ hs v => h.passed _ _ hs ((r.dom c α _ _).mp v),
   fun _ _ hs v => h.different _ _ hs ((r.dom c α _ _).mp v)⟩

theorem sheet (t : G.edge (tokens a.W a.F) q tok) (e : α = G.pair q tok)
    (cl : (C).Clock B R n) (g : Eligible B C q) {s : M.R} (hs : r.p.axis.has s) :
    Run.Sheet R B C s := by
  have d := r.dom c α s
  have l := r.label c α s
  have y (b) : ((C).full s).row b = r.p.row a s b := r.p.fullAt a s b
  constructor
  · exact fun _ h => a.price.support _ h.1.1
  · intro x b h
    rw [l]
    exact (and_iff_right ((d _).mp h)).trans (tagAt a.W a.F f a.w a.cmp a.H a.P α _ _ _).symm
  · intro x v
    obtain ⟨b,h,k⟩ := r.total ((d _).mp v) (Run.lower cl hs v)
    exact ⟨_,h,(l _ _).mpr ⟨(d _).mp v,k⟩⟩
  · intro x b
    rw [y,l,d]
    exact ⟨fun z => ⟨z.1,z⟩,And.right⟩
  · intro x y' b; rw [y]; rfl
  · intro b x u z; rw [y]
    exact fun _ _ _ => r.p.trans a s x u z
  · exact (r.p.fibreAt a s _).trans (y _).symm
  · exact fun _ h => (d _).mpr (r.sound.prev _ hs _ h).1
  intro u v
  have z : (C).fibres.row s = r.p.row a s (stamp G α) := r.p.fibreAt a s _
  unfold Fusion.pick at v
  rw [z] at v
  refine r.sound.picks s hs _ (.inr (stamped _ _)) _ v (.inr ⟨q,tok,congrArg (stamp G) e,t,?_⟩)
  intro i
  obtain ⟨j,_,k⟩ := g i
  exact ⟨_,(R5TRBooks.sides G _ (G.numeral j)).1,(k s hs).1⟩

structure Dictionary (a : Start f facts) (α : M.R) : Prop where
  rebase : ∀ x i b d j p H J, M.upper x (domain a.W a.F f) → x = name G i b (limit R (col f x)) d →
    f.At i b j p H → f.At i b (R.S j) p J → Before R J H →
    a.D.Lt (key a x (R.S j)) (key a x j)
  heads : ∀ x y i j p q H J, M.upper x (domain a.W a.F f) → M.upper y (domain a.W a.F f) →
    (a.B α).head R x i p H → (a.B α).head R y j q J → Ref f (G.col x G.zero) p (stamp G α) →
    Ref f (G.col y G.zero) q (stamp G α) →
    ((a.B α).lt x i y j ↔ a.D.Lt (key a x i) (key a y j) ∨
      key a x i = key a y j ∧ (a.B α).lt x (R.S i) y (R.S j))

theorem lex (h : Dictionary a α) : Run.Lex f B C a.D :=
  ⟨fun _ _ _ _ _ _ _ _ e v => keyAt e v,h.rebase,
   fun x y i j p q H J u v t g l k => h.heads x y i j p q H J u v t g
    ((lookupAt f x p _).mp l) ((lookupAt f y q _).mp k)⟩

structure Tests (A : Axis M) (n : ℕ) : Prop where
  pre : r.Prefixes c α n
  dict : Dictionary a α
  threshold : ∃ decode height, Run.Ink R B C a.D (sum G (point G) A) decode height
  exit : ∀ s t z b, r.p.axis.has s → (C).Prev t s → (r.p.row a t (stamp G α)).has z →
    (r.p.row a s b).has z → (names a.W).lt b (stamp G α) →
    let E := r.p.row a s b
    ¬ Bad G E ∨ ∃ u i, Chosen G a.P E u ∧ E.lt z (G.col u i) ∧ a.P.lt z (G.col u i)

variable {A : Axis M}
theorem book (t : G.edge (tokens a.W a.F) q tok) (e : α = G.pair q tok)
    (b : Table.Book f B) (y : r.Tests c α A n) (g : Eligible B C q) :
    Run.Book f B C a.D (sum G (point G) A) n := by
  have cl := r.clock c α y.pre
  refine ⟨cl,b,r.lex c α y.dict,y.threshold,fun _ => r.sheet c α t e cl g,r.marks,?_⟩
  intro s k z d h p l v u
  change (r.p.fibre a (stamp G α) |>.row k).has z at l
  rw [Page.fibreAt] at l
  unfold Run.Sender
  change let E := (r.p.full a s).row d
         ¬Bad G E ∨ ∃ u i, Chosen G a.P E u ∧ E.lt z (G.col u i) ∧ a.P.lt z (G.col u i)
  rw [Page.fullAt]
  exact y.exit s k z d h p l ((r.label c α _ _ _).mp v) u

def rel := graph G (E:=fun _ z => r.p.cmp a r.top (G.col z G.zero) (G.col z G.one))
  (fun _ z => r.p.cmpLow a (Real.const _) (G.col_def (real z) (Local.Num.const _))
    (G.col_def (real z) (Local.Num.const _)))

theorem relAt (b x y : M.R) : G.edge r.rel b (G.pair x y) ↔ r.p.cmp a r.top x y := by
  refine (graphAt G (E:=fun _ z => r.p.cmp a r.top (G.col z G.zero) (G.col z G.one))
    (fun _ z => r.p.cmpLow a (Real.const _) (G.col_def (real z) (Local.Num.const _))
      (G.col_def (real z) (Local.Num.const _))) b (G.pair x y)).trans ?_
  rw [(R5TRBooks.sides G x y).1,(R5TRBooks.sides G x y).2]

def Check (A : Axis M) (n : ℕ) (S : M.F) := ∀ q, a.Offers n S q → ∀ tok,
  G.edge (tokens a.W a.F) q tok → a.Pieces q tok ∧ a.Exit q tok ∧ ∃ c, r.Tests c (G.pair q tok) A n

theorem data (proj : r.Projects S) (h : r.Check A n S) :
    Data a.W a.F f facts n S a.bottomCmp r.rel A r.p.axis := by
  refine ⟨a.parts (r.sub proj) (fun q v t u => (h _ v t u).1),?_⟩
  intro q v tok u
  obtain ⟨_,one,c,y⟩ := h _ v tok u
  have d := a.fields (a.family (r.sub proj) v) u one
  refine ⟨_,_,rfl,d,r.roster c _ proj,r.book c _ u rfl d.book y,?_,fun x y => (r.relAt _ x y).symm⟩
  intro x y
  rw [Start.bottomCmp,relationAt,Less,finitePos,finitePos]; rfl
end Span
end
end R5TRAssembly
