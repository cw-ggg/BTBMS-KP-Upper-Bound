import R5TRRestoreWins
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TRRestore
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

open R5TRNeighbors
open R5TRPropagate (event limit Table)
variable {f} {tok u v γ α β : M.R}
open R5TRBooks (domain domainAt pos compareAt Lex)
open R5TRLastWord (Reads)
variable (facts : Facts M)
local notation "A" => frozen W f facts
local notation "tag₁" => stamp G (G.pair q tok)
local notation "start₀" => event G G.zero false
local notation "C₁" => R5TRLastWord.C f W facts
local notation "L₁" => R5TRLastWord.L f W facts

def Reading (f : Frame path R) (W : Window G) (F : M.F) (D : Frozen G) (γ x u : M.R) :=
  M.upper u (domain W F f) ∧
  ∃ y, Reads f D (Table.key (G:=G) u (pos f start₀ u)) y ∧ Aligned R D γ x y

theorem firstRead (c : Chart G (axis W) (Update f) F)
    (prev : ∃ β, Past W F p β ∧ (axis W).lt β γ) (mem : (axis W).has γ)
    (e : Names f γ p (G.col u G.zero) a) (src : f.At s a j k H) (h : i < count R a H)
    (key : Key A R p a H (root R a H i) (root R a H (R.S i)) x)
    (d : M.upper u (domain W F f)) (eq : ∃ b, G.col u G.zero = mother G s (addrAt R a j H i) b) :
    Reading f W F A γ x u := by
  obtain ⟨st,β,hβ,w⟩ := (domainAt W F f _).mp d
  obtain ⟨_,_,b,g,z⟩ := R5TRBooks.source f st
  obtain ⟨b',u'⟩ := eq
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (u'.symm.trans ((congrArg (fun t => G.col t G.zero) g).trans (aliasMother ..)))
  have col := R.succ_injective (z.symm.trans (rootAt facts src h).2.1)
  obtain ⟨y,r⟩ := R5TRLastWord.readExists A d (pos f start₀ u)
  refine ⟨d,y,r,aligned facts c prev mem e src h key (chartRegistered c hβ w) ⟨_,u'⟩ ?_⟩
  have wr := (R5TRLastWord.onSource g z).mp r
  rw [u']
  rw [R5TRLastWord.block,R5TRLastWord.original facts src h,R5TRBooks.finitePos,Ground.zero,
    f.p.zero,R5TRPropagate.starts R facts,col] at wr
  exact wr

theorem firstLex (c : Chart G (axis W) (Update f) F)
    (hx : ∀ i, (colors A).has (G.col x i)) (same : price G x = price G y)
    (win : Words.wins G (colors A) x y i) (mem : (axis W).has γ)
    (l : Reading f W F A γ x u) (r : Reading f W F A γ y v) :
    Lex W f L₁ (u,pos f start₀ u) (v,pos f start₀ v) := by
  obtain ⟨d,a,g,b⟩ := l
  obtain ⟨e,z,t,h⟩ := r
  obtain ⟨k,_,w⟩ := wins (f:=f) hx same win mem b h
  exact (compareAt W f L₁ _ _ _ _).mp ((R5TRLastWord.onDomain facts c d e start₀).mpr
    ((R5TRLastWord.onReads facts g t).mpr ⟨_,w⟩))

include facts in
theorem oldLow (h : Ref f (mother G s a p) k β) : k < owner R a := by
  obtain ⟨_,L,U,B,i,e,log,l,rfl,_⟩ := h
  obtain ⟨rfl,rfl,rfl⟩ := motherInj e
  rw [owner,R.s,R.M.lt_next_iff,R.M.next]
  exact (log.record facts).increasing facts _ _ l le_rfl

include facts in
theorem freshNames (c : Chart G (axis W) (Update f) F)
    (send : G.edge (issued W F f) (G.pair (G.pair q tok) (mother G s a p)) u) :
    Names f tag₁ (mother G s a p) (G.col u G.zero) a ∧ M.upper u (domain W F f) ∧
      ∃ β, Past W F (mother G s a p) β ∧ (axis W).lt β tag₁ := by
  obtain ⟨_,_,eq,prev,w,grow,st⟩ := (released W F f _ _).mp send
  obtain ⟨rfl,rfl⟩ := G.pair_eq eq
  refine ⟨?_,(domainAt ..).mpr ⟨st,_,stamped W _,w⟩,prev⟩
  obtain ⟨_,L,D,B,E,C,e,ex,pre,sig,_⟩ := grow
  obtain ⟨rfl,rfl,rfl⟩ := motherInj e
  obtain ⟨β,⟨h,z⟩,_⟩ := prev
  have log := unpack f ((table_iff f _).mpr (chartRegistered c h z))
  rintro k b ⟨_,_,_,_,i,g,_,l,rfl,rfl⟩
  obtain ⟨rfl,_,v⟩ := motherInj (ex.symm.trans g)
  obtain ⟨rfl,rfl,rfl⟩ := dataInj v
  rcases R.M.cleave l with lt|rfl
  · have ref : Ref f (mother G s (R.M.atIndex D L) (data G L D B))
        (owner R (R.M.atIndex E i)) (G.col C i) :=
      ⟨s,L,D,B,i,rfl,log,lt,by rw [pre.1 i lt.le],pre.2 i lt⟩
    exact .inl ⟨oldLow facts ref,ref⟩
  exact .inr ⟨by rw [pre.1 i le_rfl],sig⟩

theorem carries (c : Chart G (axis W) (Update f) F)
    (send : G.edge (issued W F f) (G.pair (G.pair q tok) p) u) (ref : Ref f p k β) :
    Ref f (G.col u G.zero) k β := by
  obtain ⟨_,_,eq,_,w,grow,_⟩ := (released W F f _ _).mp send
  obtain ⟨rfl,rfl⟩ := G.pair_eq eq
  obtain ⟨s,L,D,B,E,C,rfl,ex,pre,sig,_⟩ := grow
  obtain ⟨_,_,_,_,j,e,_,lt,rfl,rfl⟩ := ref
  obtain ⟨rfl,_,de⟩ := motherInj e
  obtain ⟨rfl,rfl,rfl⟩ := dataInj de
  rw [ex] at w ⊢
  have log := unpack f ((table_iff f _).mpr (chartRegistered c (stamped W _) w))
  exact ⟨s,_,E,C,j,rfl,log,lt.trans (R.M.lt_next _),by rw [pre.1 _ lt.le],(pre.2 _ lt).symm⟩

include facts in
/-- Two records with differing old answers cannot issue the same alias,
even at a shared time and address. -/
theorem separate (c : Chart G (axis W) (Update f) F)
    (l : G.edge (issued W F f) (G.pair (G.pair q tok) (mother G s a x)) u)
    (r : G.edge (issued W F f) (G.pair (G.pair q tok) (mother G s a y)) v)
    (left : Ref f (mother G s a x) k α) (right : Ref f (mother G s a y) k β)
    (ne : α ≠ β) : u ≠ v := by
  rintro rfl
  exact ne (refUnique f facts (carries c l left) (carries c r right))
end
end R5TRRestore
