import R5TRPropagateParent
import R5TRPropagateAxis

/-! Static alias, current root cursor, and fixed earlier names. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TRPropagate
open OneY.PairPTO.ACA GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5TRClock R5TRTrack R5TRAlignment R5UpperSeeds
open R5WCode
noncomputable section
variable {M : Model} {G : Ground M} [LinearOrder M.N] [Zero M.N]
    {R : RawModel M.pred} {m : ℕ} {path : R5TRClock.Path m G} (f : Frame path R)

/-- A fixed occurrence. The endpoint subscript also exists for exhausted rows. -/
def Source (x : M.R) (c : M.N) := ∃ i b d,
    x = Frame.name G i b (limit R c) d ∧
    program pr_column R (R.pair (f.p.stateAt i) b) = R.S c

/-- A bit of the actual chart is only needed for cuts on its domain. -/
structure Table (G : Ground M) where
  names : Axis M
  tie : Axis M
  α : M.R
  absent : M.R
  domain : M.F
  selected : M.F
  frozen : M.F
  compare : M.F
  fibres : Pools G
  columns : M.R → M.N
  labels : M.R → M.F
  full : M.R → Pools G

namespace Table
variable (T : Table G)

def X (s x : M.R) := M.upper x T.domain ∧
    ∀ h, (old G).has h → (old G).lt h s → G.edge T.selected h x

def key (x : M.R) (j : M.N) := G.pair x (G.numeral j)
def lt (x : M.R) (i : M.N) (y : M.R) (j : M.N) :=
    G.edge T.compare (key (G:=G) x i) (key (G:=G) y j)
def nameAt (x : M.R) (k : M.N) (b : M.R) := G.edge T.frozen (key (G:=G) x k) b

def head (R : RawModel M.pred) (x : M.R) (j p H : M.N) :=
    entry R (T.columns x) j = R.S (R.pair p H)

def tag (R : RawModel M.pred) (x : M.R) (j : M.N) (b : M.R) :=
  (entry R (T.columns x) j = R.zero ∧ b = T.absent) ∨
  (∃ p H, T.head R x j p H ∧ T.nameAt x p b)

def pos (R : RawModel M.pred) (n : Option M.N) (x : M.R) :=
  match n with
  | none => limit R (T.columns x)
  | some k => index R (T.columns x) (R.S k)

/-- Component tests for the literal frozen comparison. Positive heights
need no separate ordering hypothesis in this part of the clock. -/
structure Letters : Prop where
  names : Paid T.names
  tie : Paid T.tie
  named : T.names.has T.α
  genuine : T.absent ≠ T.α
  least : ∀ b, T.names.has b → b ≠ T.absent → T.names.lt T.absent b
  source : ∀ x, M.upper x T.domain → Source f x (T.columns x)
  same : ∀ x p b c, T.nameAt x p b → T.nameAt x p c → b = c
  earlier : ∀ x p q b c, M.upper x T.domain → q < p → T.nameAt x p b → T.nameAt x q c →
    T.names.lt c b
  priority : ∀ x y i j b c, M.upper x T.domain → M.upper y T.domain →
    T.tag R x i b → T.tag R y j c → T.names.lt b c → T.lt x i y j
  asymm : ∀ x y i j, M.upper x T.domain → M.upper y T.domain → T.lt x i y j → ¬T.lt y j x i
  naked : ∀ x y i j p q H, M.upper x T.domain → M.upper y T.domain →
    T.head R x i p R.zero → T.head R y j q H → T.nameAt x p T.α → T.nameAt y q T.α →
    (T.lt x i y j ↔ H ≠ R.zero ∨ (H = R.zero ∧ T.lt x (R.S i) y (R.S j)))

/-- Exact full fibres before selection. Sign α may be absent from the
selected union if its pool is good. -/
structure Sheet (R : RawModel M.pred) (s : M.R) (n : Option M.N) : Prop where
  support : ∀ x, T.X s x → T.tie.has x
  tag : ∀ x b, T.X s x → (G.edge (T.labels s) x b ↔ T.tag R x (T.pos R n x) b)
  total : ∀ x, T.X s x → ∃ b, T.names.has b ∧ G.edge (T.labels s) x b
  full : ∀ x b, ((T.full s).row b).has x ↔ T.X s x ∧ G.edge (T.labels s) x b
  cmp : ∀ x y b, ((T.full s).row b).lt x y ↔ T.lt x (T.pos R n x) y (T.pos R n y)
  trans : ∀ b x y z, let B := (T.full s).row b
                     B.has x → B.has y → B.has z → B.lt x y → B.lt y z → B.lt x z
  retained : T.fibres.row s = (T.full s).row T.α
  selected : ∀ x, G.edge T.selected s x → T.X s x
  union : ∀ u, Fusion.pick T.tie T.fibres s u → ∀ i, G.edge T.selected s (G.col u i)

/-- The finite comparison still needed from the physical query path of
§6.2. An exit must go below the initial fibre or match an earlier sender. -/
def Sender (s x b : M.R) :=
  let B := (T.full s).row b
  (¬Bad G B) ∨ ∃ u i, Chosen G T.tie B u ∧ B.lt x (G.col u i) ∧ T.tie.lt x (G.col u i)

variable {f T}

theorem visible (facts : Facts M) (h : Letters f T) {x : M.R} (d : M.upper x T.domain)
    {j p H : M.N} (a : T.head R x j p H) :
    ∃ i b e r, x = Frame.name G i b (limit R (T.columns x)) e ∧ f.At i b j p H ∧ f.Points i b j r := by
  obtain ⟨i,b,e,w,c⟩ := h.source x d
  have v : f.At i b j p H := (slot_of_column R facts c j).trans a
  obtain ⟨q,r,_,rfl,t,_⟩ := parent R facts (f.p.valid _) v
  exact ⟨i,b,e,r,w,v,_,_,v,t⟩

theorem moveParent (facts : Facts M) (h : Letters f T) {x : M.R} (d : M.upper x T.domain)
    {j p : M.N} (a : T.head R x j p R.zero) (t : T.nameAt x p T.α)
    {b} (g : T.tag R x (R.S j) b) :
    T.names.lt b T.α ∨ (b = T.α ∧ T.head R x (R.S j) p R.zero) := by
  rcases g with ⟨_,rfl⟩|⟨q,H,z,u⟩
  · exact .inl (h.least _ h.named (Ne.symm h.genuine))
  obtain ⟨i,y,_,_,c⟩ := h.source x d
  have v : f.At i y j p R.zero := (slot_of_column R facts c j).trans a
  have w : f.At i y (R.S j) q H := (slot_of_column R facts c _).trans z
  rcases nextParent f facts v w with l|⟨rfl,rfl⟩
  · exact .inl (h.earlier _ _ _ _ _ d l t u)
  exact .inr ⟨h.same _ _ _ _ u t,z⟩

end Table
end
end R5TRPropagate
