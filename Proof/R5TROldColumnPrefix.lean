import R5TRNeighborsSplit
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TROldColumn
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRFibres R5TRNeighbors
open R5TRPropagate (Window event Register)
open R5TRBooks (Picked InUnion Rule cells names namesPaid read domainAt memHead writtenTag)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {W : Window G} {F C S : M.F} {P : Axis M} {x y A tag : M.R} {s L U i : M.N}
local notation "start₀" => event G G.zero false
local notation "row₁" => firstPool W F f C S

/-- Selected aliases sharing the first `k` links of the given log. -/
def Shared (R : RawModel M.pred) (G : Ground M) (S : M.F) (s k U : M.N) (A d : M.R) :=
  ∃ L E B x, k ≤ L ∧ Prefix R G k E U B A ∧
    G.col x G.zero = mother G s (R.M.atIndex E L) (data G L E B) ∧
    Picked (G:=G) S (event G G.zero false) d x

include f in
theorem sharedLow (S : M.F) (s k U : M.N) (A : M.R) :
    Unary (M:=M) (Shared R G S s k U A) := by
  intro _ _ _ d
  refine exN ?_
  intro _ _ _ p _ l
  refine exN ?_
  intro _ _ _ q _ e
  refine exR ?_
  intro _ _ _ r _ b
  refine exR ?_
  intro _ _ _ t _ x
  have u := r.trans t
  have v := q.trans u
  have n := num (v.num l)
  have a := num (u.num e)
  have h := real (t.real b)
  have le := (n.lt (Local.Num.const k)).neg
  rw [R.less] at le
  simp only [not_lt] at le
  exact le.and ((prefixLow f (Local.Num.const k) a (Local.Num.const U) h (Real.const A)).and
    (((G.col_def (real x) (Local.Num.const G.zero)).eq (motherLow G (Local.Num.const s)
      (idxLow f a n) (dataLow G n a h))).and
      (((Real.const start₀).pair G (real ((p.trans v).real d))).edge G
        ((Real.const _).pair G (real x)) (Term.const _))))

/-- If the old row is bad, every selected extension yields a selected
alias at precisely the requested prefix, even for a nonstandard log. -/
theorem selectedPrefix (facts : Facts M) (chart : Chart G (axis W) (Update f) F)
    (table : Chart G (cells W) (Rule W F f C P) S)
    (sel : InUnion W S start₀ x)
    (source : G.col x G.zero = mother G s (R.M.atIndex U L) (data G L U A)) (lt : i < L)
    (bad : Bad G (row₁ (G.col A i))) :
    ∃ E B z, Prefix R G (R.M.S i) U E A B ∧
      G.col z G.zero = mother G s (R.M.atIndex U (R.M.S i)) (data G (R.M.S i) E B) ∧
      (names W).has (G.col A i) ∧ Picked (G:=G) S start₀ (G.col A i) z := by
  obtain ⟨T,defn⟩ := unary_family G.low (sharedLow (f:=f) S s (R.M.S i) U A)
  obtain ⟨a,ha,px⟩ := sel
  have start : M.upper a T := (defn _).mpr ⟨L,U,A,x,(R.M.next _ _).mpr lt,
    ⟨fun _ _ => rfl,fun _ _ => rfl⟩,source,px⟩
  obtain ⟨d,hd,memb,minimal⟩ := (namesPaid W).wf T ⟨a,ha,start⟩
  obtain ⟨K,E,B,z,k,p,eq,hit⟩ := (defn _).mp memb
  obtain ⟨adm,u,ch,t,rfl⟩ := (read table (R5TRPropagate.here G _ _) hd z).mp hit
  have mem := ch.1.1 t
  obtain ⟨st,β,hβ,write⟩ := (domainAt W F f _).mp mem.1.1
  obtain rfl := R5TRBooks.unique facts (memHead W F f chart mem.1.1 mem.2)
    (memHead W F f chart mem.1.1 (writtenTag facts chart st hβ write))
  rw [eq] at write
  obtain ⟨_,_,⟨_,j,D,V,_,_,_,he,pre,sig,_,issued⟩,_⟩ := (chartAt chart hβ).mp write
  obtain ⟨rfl,_,de⟩ := motherInj he
  obtain ⟨rfl,rfl,rfl⟩ := dataInj de
  have ij := R.M.lt_next_iff.mp ((R.M.next _ _).mp k)
  have label := p.2 i (R.M.lt_next _)
  rcases ij.eq_or_lt with rfl|short
  · rw [label,sig]
    exact ⟨E,B,_,⟨fun n h => (p.1 n h).symm,fun n h => (p.2 n h).symm⟩,
      by rw [p.1 _ le_rfl]; exact eq,hd,hit⟩
  have sort := R5TRBooks.sorted chart _ hβ _ _ _ _ write
  have low := (sort i (short.trans (R.M.lt_next j))).1
  have lower := (sort j (R.M.lt_next j)).2.2 i short
  rw [sig] at lower
  have keep := adm.resolve_right (fun first => first _ (.inr low) (.inr ⟨low,hβ,lower⟩)
    (by rw [←label]; exact bad))
  obtain ⟨⟨q,tok,stampEq,_,mothers⟩,_⟩ := keep
  rw [stampEq] at issued
  obtain ⟨_,_,r,_,_,_,_,pair,slot,_,_⟩ := sentOfStamp f issued
  obtain ⟨rfl,rfl⟩ := G.pair_eq pair
  obtain ⟨b,y,hb,earlier,mom,chosen⟩ := mothers r
  have bound := (R.M.next _ _).mpr short
  refine (minimal b hb earlier ((defn _).mpr ⟨j,D,V,y,bound,⟨?_,?_⟩,?_,chosen⟩)).elim
  · exact fun n h => (p.1 n h).trans (pre.1 n (h.trans bound)).symm
  · exact fun n h => (p.2 n h).trans (pre.2 n (h.trans_le bound)).symm
  rw [Register.mom,slot,name,(Rows.fields _ _ _).2] at mom
  exact mom
end
end R5TROldColumn
