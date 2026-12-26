import R5TRMixedWeak
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRMixed
open R5TRNeighbors
open R5TRLastWord (trunk)
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open R5TRSplit
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window)
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) {D : Frozen G}
  {W : Window G} {F : M.F} {p q x y : M.R} {n : ℕ} {i a H b J j l r k s t d z : M.N}

open R5TRAssembly (Start Span)
open R5TRAssembly.Request (allSlots)
open R5TRClosed (physicalAddr record)
open R5TRClosedKeys (trunkLow countLow childLow)
open R5TRTerminal (Read Body Children selected good)
open R5TRPropagate (limit)
open R5TRSibling (Fork AtName dictionary)
open R5TRBooks (col domainAt)
variable {f} {facts : Facts M} {T : Start f facts} {ρ : Span T}
  {u v w e τ γ : M.R} {X : Type} {Γ : Ctx M X}
local notation "Q" => allSlots G q
local notation "σ" => G.pair Q τ
local notation "H₀" => trunk R (f.p.stateAt s) a
local notation "B₀" => physicalAddr R a (root R a H₀ i)
local notation "D₀" => dictionary T.W f facts
local notation "mixed" => Pools.row (R5TRSibling.pool T) q

variable (T)
def Prints (x y : M.R) := ∃ s a p, G.col x G.zero = mother G s a p ∧
    Row R T.D (mother G s a p) a (trunk R (f.p.stateAt s) a) y

theorem printsLow : Binary (M:=M) (Prints T) := by
  intro _ _ _ _ x y
  refine exN ?_
  intro _ _ _ u _ s
  refine exN ?_
  intro _ _ _ v _ a
  refine exR ?_
  intro _ _ _ l _ p
  have m := u.trans (v.trans l)
  have h := num ((v.trans l).num s)
  have k := num (l.num a)
  have b := motherLow G h k (real p)
  exact ((G.col_def (real (m.real x)) (Local.Num.const G.zero)).eq b).and
    (rowLow T.D f b k (trunkLow f h k) (real (m.real y)))

def Occurs (q x p : M.R) (s a i : M.N) := ∃ z, G.col (G.col q z) G.zero = mother G s a p ∧
  let H := trunk R (f.p.stateAt s) a
  i < count R a H ∧ Key T.D R (mother G s a p) a H (root R a H i) (root R a H (R.S i)) x

theorem occursLow (q : M.R) {s a i : X → M.N} {x p : X → M.R} (u : Local.Num Γ s)
    (v : Local.Num Γ a) (t : Local.Num Γ i) (z : Real Γ x) (w : Real Γ p) :
    Simple Γ (fun j => Occurs T q (x j) (p j) (s j) (a j) (i j)) := by
  have h := trunkLow f u v
  have o := ((appLow (R:=R) (program_pr pr_number) v).next G).pair G h
  have l := appLow (R:=R) (program_pr pr_place) (o.pair G t)
  have r := appLow (R:=R) (program_pr pr_place) (o.pair G (t.next G))
  have b := motherLow G u v w
  have K := R5TRSplit.keyLow T.D f b v h l r z
  simp only [Ground.pack,Ground.succ,f.p.pack,f.p.succ] at K
  have lt := t.lt (countLow f u v)
  simp only [R.less] at lt
  exact exN fun _ k _ n => ((G.col_def (G.col_def (Real.const q) (num n)) (Local.Num.const G.zero)).eq
    (b.comp k)).and ((lt.and K).comp k)

def Site (q x y : M.R) := ∃ s a i p, Occurs T q x p s a i ∧ y = record G s (R5TRClosedKeys.child R (f.p.stateAt s) a i)

theorem sitesLow (q : M.R) : Binary (M:=M) (Site T q) := by
  intro _ _ _ _ x y
  refine exN ?_
  intro _ _ _ u _ s
  refine exN ?_
  intro _ _ _ v _ a
  refine exN ?_
  intro _ _ _ h _ i
  refine exR ?_
  intro _ _ _ l _ p
  have m := u.trans (v.trans (h.trans l))
  have S := num ((v.trans (h.trans l)).num s)
  have A := num ((h.trans l).num a)
  have I := num (l.num i)
  exact (occursLow T q S A I (real (m.real x)) (real p)).and
    ((real (m.real y)).eq (motherLow G S (childLow f S A I) (Real.const _)))

def keys (q : M.R) := letters G (colors T.D) (R5TRBooks.graph G (sitesLow T q)) (colorsPaid T.D) T.w

variable {T}
theorem domain : (keys T q).alphabet.has x ↔ ∃ s a i p, Occurs T q x p s a i := by
  constructor
  · rintro ⟨_,_,h⟩
    obtain ⟨_,_,_,_,e,_⟩ := (R5TRBooks.graphAt G (sitesLow T q) _ _).mp h
    exact ⟨_,_,_,_,e⟩
  rintro ⟨s,a,i,p,e⟩
  refine ⟨?_,_,(R5TRBooks.graphAt G (sitesLow T q) _ _).mpr ⟨_,_,_,_,e,rfl⟩⟩
  obtain ⟨_,_,_,key⟩ := e
  exact fun j => (changeAt T.D f facts _).mem _ _ (T.D.letterMem ..) (key j)

theorem fromMother (h : ρ.mothers.has x) (eq : G.col x G.zero = mother G s a p) :
    Written G (axis T.W) T.F (mother G s a p) ∧ x = name G s a (limit R (col f x)) p ∧
    program pr_column R (R.pair (f.p.stateAt s) a) = R.S (col f x) := by
  obtain ⟨st,wr⟩ := (domainAt ..).mp (ρ.sound.source _ h.1.1)
  rw [eq] at wr
  obtain ⟨_,_,_,u,g⟩ := R5TRBooks.source f st
  rw [u,aliasMother] at eq
  obtain ⟨rfl,rfl,rfl⟩ := motherInj eq
  exact ⟨wr,u,g⟩

theorem rowMem (h : Prints T (G.col q z) v) (l : G.col v i = embed G x) :
    (keys T q).alphabet.has x := by
  obtain ⟨s,a,p,eq,r⟩ := h
  obtain ⟨u,g⟩ := readDigit r l
  exact domain.mpr ⟨s,a,i,p,z,eq,u,g⟩

theorem valid (h : ρ.mothers.has (G.col q z)) (g : Prints T (G.col q z) v) :
    (words G (keys T q).alphabet).has v := by
  let L := keys T q
  obtain ⟨s,a,p,eq,row⟩ := id g
  obtain ⟨wr,_,src⟩ := fromMother h eq
  have mem (i) : (sum G (point G) L.alphabet).has (G.col v i) := by
    rcases row i with ⟨_,y,_,r⟩|⟨_,r⟩
    · exact .inr ⟨y,rowMem g r.symm,r⟩
    exact .inl ⟨_,rfl,r⟩
  refine ⟨mem,weak (paddedDef L) (paddedLinear L) mem ?_,count R a (trunk R (f.p.stateAt s) a),
    ((row _).resolve_left (fun t => (lt_irrefl _ t.1))).2.symm⟩
  intro i lt
  rcases lt with ⟨⟨_,_,a⟩,⟨_,_,b⟩|⟨_,_,c,_⟩⟩|⟨⟨x,_,a⟩,⟨y,_,b⟩,c⟩
  · rcases row i with ⟨_,_,_,h⟩|⟨d,_⟩
    · exact apart G _ _ (a.trans h.symm)
    rcases row (G.succ i) with ⟨h,_⟩|⟨_,h⟩
    · unfold Ground.succ at h
      rw [f.p.succ,R.s] at h
      exact d ((R.M.lt_next _).trans h)
    exact apart G _ _ (h.trans b.symm)
  · exact c.1 rfl
  rw [←a,←b] at c
  obtain ⟨j,g⟩ := (tagLt G L.alphabet _ x y).mp c
  unfold Ground.succ at b
  rw [f.p.succ] at b
  obtain ⟨l,w⟩ := readDigit row b.symm
  exact weakAt facts ⟨_,_,src,rfl⟩ l (oldOrdered facts T.writes wr src rfl l) (readDigit row a.symm).2 w j g

def rows (actual : T.L = R5TRLastWord.L f T.W facts) (v : Chosen G T.P ρ.mothers q) :
    Read G (selected G ρ.mothers q) (words G (keys T q).alphabet) where
  graph := R5TRBooks.graph G (printsLow T)
  total := by
    rintro _ ⟨h,z,rfl⟩
    obtain ⟨s,a,p,e,_⟩ := R5TRBooks.source f ((domainAt ..).mp (ρ.sound.source _ h.1.1)).1
    obtain ⟨y,r,_⟩ := rowExists T.D f facts (mother G s a p) a (trunk R (f.p.stateAt s) a)
    have t : Prints T (G.col q z) y := ⟨s,a,p,by rw [e,aliasMother],r⟩
    exact ⟨y,valid h t,(R5TRBooks.graphAt G (printsLow T) _ _).mpr t⟩
  strict := by
    rintro _ _ x y ⟨_,z,rfl⟩ ⟨_,t,rfl⟩ lt _ _ l r
    have left := (R5TRBooks.graphAt G (printsLow T) _ _).mp l
    have right := (R5TRBooks.graphAt G (printsLow T) _ _).mp r
    obtain ⟨s,a,p,e,h⟩ := id left
    obtain ⟨s',b,p',e',h'⟩ := id right
    obtain ⟨_,n,src⟩ := fromMother (v.1.1 _) e
    obtain ⟨_,n',dst⟩ := fromMother (v.1.1 _) e'
    obtain ⟨u,m,_⟩ := T.D.existsWhole R (mother G s a p) a (trunk R (f.p.stateAt s) a)
    obtain ⟨w,k,_⟩ := T.D.existsWhole R (mother G s' b p') b (trunk R (f.p.stateAt s') b)
    obtain ⟨j,d⟩ := (R5TRLater.compare actual (v.1.1 _) (v.1.1 _) ⟨_,_,_,n,m⟩ ⟨_,_,_,n',k⟩).mp lt
    obtain ⟨i,g⟩ := geometry (f:=f) facts ⟨_,_,src,rfl⟩ ⟨_,_,dst,rfl⟩ m k d
    obtain ⟨s,_,c,o⟩ := transferFirst f facts m k h h' d g
    refine ⟨i,s,?_⟩
    rcases o with a|⟨_,a,b⟩
    · exact .inl ⟨⟨_,rfl,a.symm⟩,.inl ⟨_,rowMem right c,c.symm⟩⟩
    exact .inr ⟨⟨_,rowMem left a,a.symm⟩,⟨_,rowMem right c,c.symm⟩,_,_,b,a.symm,c.symm⟩
end
end R5TRMixed
