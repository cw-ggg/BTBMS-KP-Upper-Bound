import R5TRPriceOrder
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRPrice
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks
open scoped R5WCode
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {X : Type} {Γ : Ctx M X}
  {W : Window G} {F H C : M.F} {P : Axis M} {x y z q tok t : M.R}

/-- Same forest occurrence and a strict prefix of both frozen fields.
The unused tails of the two encodings need not coincide. -/
def Ancestor (f : Frame path R) (x y : M.R) := ∃ s n D A i E B,
    G.col x G.zero = mother G s (R.M.atIndex D n) (data G n D A) ∧
    Log f s n D A ∧ i < n ∧ Prefix R G i D E A B ∧
    G.col y G.zero = mother G s (R.M.atIndex D i) (data G i E B)

theorem Ancestor.trans (h : Ancestor f x y) (k : Ancestor f y z) : Ancestor f x z := by
  obtain ⟨s,n,D,A,i,E,B,ex,l,li,p,ey⟩ := h
  obtain ⟨_,_,_,_,j,U,V,e,_,lj,r,ez⟩ := k
  obtain ⟨rfl,_,v⟩ := motherInj (ey.symm.trans e)
  obtain ⟨rfl,rfl,rfl⟩ := dataInj v
  refine ⟨s,n,D,A,j,U,V,ex,l,lj.trans li,⟨?_,?_⟩,?_⟩
  · exact fun a b => (r.1 a b).trans (p.1 a (b.trans lj.le))
  · exact fun a b => (r.2 a b).trans (p.2 a (b.trans lj))
  rwa [p.1 j lj.le] at ez

theorem Ancestor.strict (h : Ancestor f x y) (facts : Facts M) : cost f x < cost f y := by
  obtain ⟨_,_,_,_,_,_,_,a,l,i,_,b⟩ := h
  rw [costAt f a,costAt f b]
  exact history f facts l i le_rfl

theorem Ancestor.priceLt (h : Ancestor f x y) (facts : Facts M) (W : Window G) (F : M.F)
    (w : HasW G) : (price f W F w).lt x y := .inl (h.strict facts)

/-- Reading the original request at an arbitrary cursor locates the exact
mother in the request, including her full frozen record. -/
theorem originAt (facts : Facts M) (c : Chart G (axis W) (Update f) F)
    (d : M.upper x (domain W F f)) {j : M.N} (a : Tag f x j (stamp G (G.pair q tok))) :
    ∃ r s u v k e g,
      G.col x G.zero = mother G s v e ∧ Register.mom G q r = mother G s u g ∧
      Written G (axis W) F (mother G s u g) ∧
      InHeight R (R.pair u k) v ∧ f.Points s v j u ∧
      ∀ y, G.col y G.zero = Register.mom G q r → Ancestor f x y := by
  obtain ⟨st,β,hβ,edge⟩ := (domainAt W F f x).mp d
  obtain ⟨p,J,ent,s,n,D,A,i,ex,l,li,rfl,stampEq⟩ := a.resolve_left
    (fun h => notAbsent W (stamped W _) h.2)
  rw [ex] at edge
  obtain ⟨E,B,_,_,γ,pre,hγ,_,write,_,_,_,_,r,k,z,_,_,e,slot,_,inside⟩ :=
    chartOrigin (axisPaid W) c hβ edge li stampEq
  obtain ⟨rfl,rfl⟩ := G.pair_eq e
  have eq : Register.mom G q r = mother G s (R.M.atIndex D i) (data G i E B) := by
    rw [Register.mom,slot,name,(Rows.fields _ _ _).2]
  obtain ⟨_,_,_,aliasEq,src⟩ := source f st
  have mx := (congrArg (fun y => G.col y G.zero) aliasEq).trans (aliasMother G _ _ _ _)
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (mx.symm.trans ex)
  have real := f.recordPoints facts (l.record facts) (i:=i) (j:=k) (l:=j) li inside
    ((slot_of_column R facts src j).trans ent)
  exact ⟨_,_,_,_,_,_,_,ex,eq,⟨γ,hγ,write⟩,real.1,real.2,
    fun y u => ⟨_,_,_,_,_,_,_,ex,l,li,pre,u.trans eq⟩⟩

/-- Selection of the offered family is used only here. -/
theorem selectedParent (facts : Facts M) (c : Chart G (axis W) (Update f) F)
    (d : M.upper x (domain W F f)) {j : M.N} (a : Tag f x j (stamp G (G.pair q tok)))
    (sel : Family W H t q) : ∃ y, InUnion W H t y ∧ Ancestor f x y := by
  obtain ⟨r,_,_,_,_,_,_,_,_,_,_,_,get⟩ := originAt facts c d a
  obtain ⟨y,e,u⟩ := sel r
  exact ⟨y,u,get y e⟩

end
end R5TRPrice
