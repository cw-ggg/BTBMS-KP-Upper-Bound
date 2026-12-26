import R5TRExtraStart
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000
namespace R5TRExtraStart
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRHigher
open R5TRAssembly (base)
open Port.R5TRAssembly (Start Program)
open Port.R5TRCursor (program)
open R5TRAssembly.Request (allSlots)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) (facts : Facts M)
  (w : HasW G) (sch : RealClock.Scheme G)
local notation "A" => Start.actual f facts w sch
local notation "J" => program A

/-- 仅需当前不可付的新色与当前下降请求。 -/
structure Here (i : ℕ) (s : Stage G) (u : Program.State A s) (q tok : M.R) : Prop where
  early : i < m-1
  done : (J).plan.Done (base G) i s
  trace : (J).Trace i s u
  history : History (J).plan (base G) i s u.r.p.axis
  fail : ¬ Paid ((A).rows i s).colors
  request : ((A).rows i s).Request q
  family : (A).FamilyAt q
  token : G.edge (tokens (A).W (A).F) q tok

def OldCheck := ∀ i s u q tok, Here f facts w sch i s u q tok → Strict A q

def BareCheck := ∀ i s u q tok, Here f facts w sch i s u q tok → Bad G (bottom A q tok) → (A).Exit q tok

def PageCheck := ∀ i s u q tok, Here f facts w sch i s u q tok → Bad G (bottom A q tok) →
  (A).Exit q tok → 0 < i → Port.R5TRDictionary.Exit u (G.pair q tok)

/-- 可先以传播直接排除坏行替代两项换标检查。 -/
theorem lastOfRequest (hm : 2 ≤ m) (oldCheck : OldCheck f facts w sch)
    (noBad : ∀ i s u q tok, Here f facts w sch i s u q tok → ¬ Bad G (bottom A q tok)) :
    ∃ s, (J).plan.Done (base G) (m-1) s ∧ ∃ u, (J).Trace (m-1) s u ∧
      ∃! q, Chosen G (A).P u.r.mothers q := by
  refine (frontier f facts w sch hm).resolve_right ?_
  rintro ⟨i,l,s,d,u,t,h,b,q,r,fam,⟨tok,e,_⟩,faults⟩
  have z : Here f facts w sch i s u q tok := ⟨l,d,t,h,b,r,fam,e⟩
  rcases faults tok e with ⟨γ,v,x,y,loc,p,hx,hy,bad,fail⟩|⟨bad,_⟩
  · exact fail (oldCheck _ _ _ _ _ z γ v x y loc p hx hy bad)
  exact noBad _ _ _ _ _ z bad

/-- 三项合流。三项只针对同一已达阶段的当前下降请求和唯一真令牌。 -/
theorem lastOfChecks (hm : 2 ≤ m) (oldCheck : OldCheck f facts w sch)
    (bare : BareCheck f facts w sch) (page : PageCheck f facts w sch) :
    ∃ s, (J).plan.Done (base G) (m-1) s ∧ ∃ u, (J).Trace (m-1) s u ∧
      ∃! q, Chosen G (A).P u.r.mothers q := by
  apply lastOfRequest f facts w sch hm oldCheck
  intro i s u q tok h bad
  have off : (A).Offers i ((A).mothersOf s) q := ⟨h.request.1.1,h.request.2⟩
  have one := bare _ _ _ _ _ h bad
  have out : Port.R5TRDictionary.Exit u (G.pair q tok) := by
    rcases Nat.eq_zero_or_pos i with rfl|p
    · have tr := h.trace
      cases tr
      exact fun _ _ _ _ adj => (adj.2.2.1.1 rfl).elim
    exact page _ _ _ _ _ h bad one p
  rw [← ordinaryBottom off h.token] at bad
  obtain ⟨z⟩ := routes h.trace rfl off h.token one out bad
  obtain ⟨_,v⟩ := z.carry bad
  exact empty off u.r.rel _ (v.1 G.zero)

end
end R5TRExtraStart
