import R5TRExtraStartRoute
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
namespace R5TRExtraStart
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRFibres
open R5TRPropagate (Window event Register)
open R5TRBooks (Picked InUnion cells names namesPaid domainAt)
open Port.R5TRBooks (memHead writtenTag)
open Port.R5TRAssembly (Start)
open R5TROldColumn (sharedLow)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {W : Window G} {F C S : M.F} {P : Axis M} {x y A tag : M.R} {s L U i : M.N}
local notation "start₀" => event G G.zero false
local notation "row₁" => Core.R5TRNeighbors.firstPool W F f C S

def bottom (a : Start f facts) (q tok : M.R) := Port.R5TRJoined.row a (stamp G (G.pair q tok))

theorem rowAt (a : Start f facts) {b : M.R} (z : (axis a.W).has b) (x : M.R) :
    (Port.R5TRJoined.row a b).has x ↔ Static f x ∧ G.edge a.F b (G.col x G.zero) := by
  change R5TRBooks.BeforeCut _ _ _ _ _ _ ∧ Core.R5TRBooks.Tag _ _ _ _ ↔ _
  rw [Core.R5TRBooks.firstBefore a.w]
  constructor
  · rintro ⟨h,t⟩
    obtain ⟨d,β,l,w⟩ := (domainAt a.W a.F f x).mp h
    have e := Core.R5TRBooks.unique facts (memHead a.W a.F f a.writes h t)
      (memHead a.W a.F f a.writes h (writtenTag facts a.writes d l w))
    exact ⟨d,e.symm ▸ w⟩
  rintro ⟨d,w⟩
  exact ⟨(domainAt a.W a.F f x).mpr ⟨d,_,z,w⟩,writtenTag facts a.writes d z w⟩

theorem bottomAt (a : Start f facts) (q tok x : M.R) :
    (bottom a q tok).has x ↔ Static f x ∧ G.edge a.F (stamp G (G.pair q tok)) (G.col x G.zero) :=
  rowAt a (stamped a.W _) x

theorem dispatched {a b : M.N} {d q tok : M.R}
    (h : R5TRExtraLog.Issued f s a b d (stamp G (G.pair q tok))) :
    ∃ r, Register.mom G q r = mother G s a d := by
  rcases R5TRExtraLog.dispatchOfStamp f h with ⟨_,_,r,_,_,_,_,pair,slot,_⟩|⟨v,_,i,e,mom⟩
  · obtain ⟨rfl,rfl⟩ := G.pair_eq pair
    exact ⟨r,by rw [Register.mom,slot,name,(Rows.fields _ _ _).2]⟩
  obtain ⟨rfl,rfl⟩ := G.pair_eq e
  refine ⟨G.pack i G.zero,?_⟩
  change Rows.mother G _ = _
  rw [R5TRAssembly.Request.motherAt,Ground.pack,G.ar.raw.left_pair,mom]

theorem selectedPrefix (facts : Facts M) (chart : Gate f (axis W) F)
    (table : Chart G (cells W) (Core.R5TRBooks.Rule W F f C P) S)
    (sel : InUnion W S start₀ x)
    (source : G.col x G.zero = mother G s (R.M.atIndex U L) (R5TRRegistration.data G L U A)) (lt : i < L)
    (bad : Bad G (row₁ (G.col A i))) :
    ∃ E B z, Prefix R G (R.M.S i) U E A B ∧
      G.col z G.zero = mother G s (R.M.atIndex U (R.M.S i)) (R5TRRegistration.data G (R.M.S i) E B) ∧
      (names W).has (G.col A i) ∧ Picked (G:=G) S start₀ (G.col A i) z := by
  obtain ⟨T,defn⟩ := unary_family G.low (sharedLow (f:=f) S s (R.M.S i) U A)
  obtain ⟨a,ha,px⟩ := sel
  have start : M.upper a T := (defn _).mpr ⟨L,U,A,x,(R.M.next _ _).mpr lt,
    ⟨fun _ _ => rfl,fun _ _ => rfl⟩,source,px⟩
  obtain ⟨d,hd,memb,minimal⟩ := (namesPaid W).wf T ⟨a,ha,start⟩
  obtain ⟨K,E,B,z,k,p,eq,hit⟩ := (defn _).mp memb
  obtain ⟨adm,u,ch,t,rfl⟩ := (Core.R5TRBooks.read table (R5TRPropagate.here G _ _) hd z).mp hit
  have mem := ch.1.1 t
  obtain ⟨st,β,hβ,write⟩ := (domainAt W F f _).mp mem.1.1
  obtain rfl := Core.R5TRBooks.unique facts (memHead W F f chart mem.1.1 mem.2)
    (memHead W F f chart mem.1.1 (writtenTag facts chart st hβ write))
  rw [eq] at write
  obtain ⟨_,_,⟨_,j,D,V,_,_,_,he,pre,sig,_,issued⟩,_⟩ := read chart hβ write
  obtain ⟨rfl,_,de⟩ := motherInj he
  obtain ⟨rfl,rfl,rfl⟩ := dataInj de
  have ij := R.M.lt_next_iff.mp ((R.M.next _ _).mp k)
  have label := p.2 i (R.M.lt_next _)
  rcases ij.eq_or_lt with rfl|short
  · rw [label,sig]
    exact ⟨E,B,_,⟨fun n h => (p.1 n h).symm,fun n h => (p.2 n h).symm⟩,
      by rw [p.1 _ le_rfl]; exact eq,hd,hit⟩
  have sort := Port.R5TRBooks.sorted chart _ hβ _ _ _ _ write
  have low := (sort i (short.trans (R.M.lt_next j))).1
  have lower := (sort j (R.M.lt_next j)).2.2 i short
  rw [sig] at lower
  have keep := adm.resolve_right (fun first => first _ (.inr low) (.inr ⟨low,hβ,lower⟩)
    (by rw [←label]; exact bad))
  obtain ⟨⟨q,tok,stampEq,_,mothers⟩,_⟩ := keep
  rw [stampEq] at issued
  obtain ⟨r,slot⟩ := dispatched issued
  obtain ⟨b,y,hb,earlier,mom,chosen⟩ := mothers r
  have bound := (R.M.next _ _).mpr short
  refine (minimal b hb earlier ((defn _).mpr ⟨j,D,V,y,bound,⟨?_,?_⟩,?_,chosen⟩)).elim
  · exact fun n h => (p.1 n h).trans (pre.1 n (h.trans bound)).symm
  · exact fun n h => (p.2 n h).trans (pre.2 n (h.trans_le bound)).symm
  rw [slot] at mom
  exact mom
end
end R5TRExtraStart
