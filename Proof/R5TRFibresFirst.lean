import R5TRFibresFrozen
import R5TRFibresLayout
import R5TRPropagateEntrance
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRFibres
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback
noncomputable section
open R5TRPropagate R5WCode
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {G : Ground M} (W : Window G) (F : M.F)
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} (f : Frame path R) (facts : Facts M)

/-- The domain can contain unrelated writes. Only the cell of the chosen
stamp must be present. Only the queried stamp is compared here. -/
structure Fields (B : Table G) (α : M.R) : Prop where
  book : Table.Book f B
  sign : B.α = stamp G α
  writes : ∀ x, M.upper x B.domain → Written G (axis W) F (G.col x G.zero)
  cover : ∀ x, Static f x → G.edge F (stamp G α) (G.col x G.zero) → M.upper x B.domain
  query : ∀ x k, M.upper x B.domain →
    (B.nameAt x k B.α ↔ G.col ((frozen W f facts).data (G.col x G.zero)) k = stamp G α)

variable {W F f facts} {B : Table G} {α x q tok : M.R}

theorem actualBottom (facts : Facts M) (c : Chart G (axis W) (Update f) F) (cmp : M.F)
    (u : G.edge (tokens W F) q tok) (x : M.R) :
    ((bottom W F f cmp).row q).has x ↔ Static f x ∧ G.edge F (stamp G (G.pair q tok)) (G.col x G.zero) := by
  rw [bottomAt W F f cmp u]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,v,_⟩
    obtain ⟨_,_,e,_,z,_,d⟩ := (released W F f _ _).mp v
    obtain ⟨rfl,_⟩ := G.pair_eq e
    exact ⟨d,z⟩
  rintro ⟨d,z⟩
  obtain ⟨p,_,v,h⟩ := (chartAt c (stamped W _) ).mp z
  rcases h with ⟨_,_,e⟩|⟨b,k,h,l⟩
  · exact (G.ar.succ_ne _ (G.numeral_inj (G.pair_eq e).1)).elim
  exact releaseOrigin W F f facts (p:=p) ((released W F f _ _).mpr
    ⟨_,p,rfl,⟨b,⟨h,k⟩,l⟩,z,v,d⟩)

theorem Fields.firstHead (d : Fields W F f facts B α) (c : Chart G (axis W) (Update f) F)
    (h : M.upper x B.domain) {β : M.R} (k : (axis W).has β)
    (w : G.edge F β (G.col x G.zero)) :
    ∃ p H, B.head R x (B.pos R (some G.zero) x) p H ∧ Ref f (G.col x G.zero) p β := by
  obtain ⟨s,b,e,ex,col⟩ := d.book.source x h
  have mx : G.col x G.zero = mother G s b e := (congrArg (fun t => G.col t G.zero) ex).trans (aliasMother G _ _ _ _)
  rw [mx] at w ⊢
  obtain ⟨_,_,⟨t,L,U,A,V,C,_,eq,pre,tag,⟨r,J,y,v,_⟩,_⟩,_⟩ := (chartAt c k).mp w
  obtain ⟨rfl,rfl,rfl⟩ := motherInj eq
  have same := R.succ_injective (Eq.trans (Eq.symm y) col)
  rw [same] at v
  have log := unpack f ((table_iff f _).mpr (chartRegistered c k w))
  refine ⟨_,J,?_,_,_,_,_,L,rfl,log,R.M.lt_next _,rfl,tag⟩
  rw [←pre.1 L le_rfl]
  dsimp only [Table.head,Table.pos,Ground.zero,R5TRPropagate.entry]
  rw [f.p.zero,starts R facts,←(firstLaw R facts _).2.2.2]
  exact v

theorem Fields.firstTag (d : Fields W F f facts B α) (c : Chart G (axis W) (Update f) F)
    (h : M.upper x B.domain) :
    B.tag R x (B.pos R (some G.zero) x) B.α ↔ G.edge F (stamp G α) (G.col x G.zero) := by
  constructor
  · intro t
    obtain ⟨k,J,v,g⟩ := Table.read d.book.toLetters t
    obtain ⟨β,z,y⟩ := d.writes x h
    obtain ⟨p,H,u,r⟩ := d.firstHead c h z y
    obtain ⟨rfl,_⟩ := Table.single v u
    have r' := (queried W f facts _ _ _).mp ((d.query x k h).mp g)
    rwa [refUnique f facts r' r]
  intro t
  obtain ⟨p,H,u,r⟩ := d.firstHead c h (stamped W _) t
  exact .inr ⟨p,H,u,(d.query x p h).mpr ((queried W f facts _ _ _).mpr r)⟩

omit [LinearOrder M.N] [Zero M.N] in
theorem firstDomain (B : Table G) (w : HasW G) (x : M.R) :
    B.X (event G G.zero false) x ↔ M.upper x B.domain := by
  refine ⟨And.left,fun u => ⟨u,?_⟩⟩
  intro t h e
  have a := R5TRPropagate.paid G w
  rcases R5TRPropagate.view G h with rfl|⟨j,r,rfl⟩
  · exact (notLast G a (here G _ _) e).elim
  have z := (increasing G a e).resolve_right (by simp)
  exact (G.ar.zero _ z).elim

theorem Fields.firstMem (d : Fields W F f facts B (G.pair q tok)) (w : HasW G)
    (c : Chart G (axis W) (Update f) F) (u : G.edge (tokens W F) q tok) (cmp : M.F) (x : M.R) :
    (B.fibres.row (event G G.zero false)).has x ↔ ((bottom W F f cmp).row q).has x := by
  have a := d.book.finite G.zero false
  rw [a.retained,a.full,actualBottom facts c cmp u]
  constructor
  · rintro ⟨v,e⟩
    exact ⟨⟨_,d.book.source _ v.1⟩,(d.firstTag c v.1).mp ((a.tag _ _ v).mp e)⟩
  rintro ⟨v,e⟩
  have h := d.cover x v e
  have k := (firstDomain B w _).mpr h
  exact ⟨k,(a.tag _ _ k).mpr ((d.firstTag c h).mpr e)⟩

end
end R5TRFibres
