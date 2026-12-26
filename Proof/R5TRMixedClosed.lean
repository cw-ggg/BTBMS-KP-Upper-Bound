import R5TRClosedStrictLog
import R5TRClosedSelectDomain
import R5TRMixedPay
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

open R5TRLastWord (measure cutRoot strip trail)
open R5TRRestore (cropped)
open R5TRJoined (closed chosen)
open R5TRBooks (graphAt)
open R5TRPrice (costAt dropAt)

theorem closedBody (facts : Facts M) (c : Closed f s (physicalAddr R a (root R a H i)))
    (src : program pr_column R (R.pair (f.p.stateAt s) a) = R.S k) (eqH : H = trunk R (f.p.stateAt s) a) (l : i < count R a H)
    (w : D.Whole R p (physicalAddr R a (root R a H i)) (cropped R a H i) u)
    (g : D.Whole R (stop G) R.zero (R5TRClosed.key R (f.p.stateAt s) (physicalAddr R a (root R a H i))) v) :
    G.col u (R.S R.zero) = stop G ∧ ∀ t, G.col u (R.S (R.S t)) = G.col v t := by
  let r := physicalAddr R a (root R a H i)
  let b := body R a H i
  let T := trunk R (f.p.stateAt s) r
  let cut := program pr_skip R b
  let P := cutRoot R b cut T
  have eq : P = cropped R a H i := by
    unfold P T r
    subst H; rw [(R5TRClosed.shape facts (f.p.valid s) a _ i src).2 l]
  rw [←eq] at w
  have m (t) := (measure R facts b cut T t).2.2.2
  have empty : R5TRPropagate.entry R b cut = R.zero := by
    obtain ⟨_,z,t⟩ := c
    subst H
    have ec := R.succ_injective (z.symm.trans (rootAt (f:=f) facts s a l).1)
    rw [ec] at t
    change program pr_rAt R _ = _
    rw [←(firstLaw R facts _).2.2.2,t]
    exact transfer facts R (P:=fun B _ => program pr_first B B.zero = B.zero)
      (by track_pr) (by intro _; action_std; rfl) R.zero
  have z := (m R.zero).2.2.2 empty
  refine ⟨R5TRLastWord.close f w (by simpa only [P,z] using (m R.zero).1),?_⟩
  intro t
  have zeroAdd := transfer facts R (P:=fun B n => add B B.zero n = n) (by track_pr)
    (by intro n; unfold add; action_std; omega) t
  have read : raw R P (R.S (R.S t)) = raw R T t := by simpa only [P,z,zeroAdd] using (m t).2.1
  obtain ⟨x,h,_⟩ := D.existsWhole R p r T
  refine (R5TRLastWord.rawEq f w h read).trans (R5TRRestore.loweredLetter (f:=f) facts h g ?_)
  intro n e lt
  obtain ⟨U,B,log,tip⟩ := beginLog f c
  obtain ⟨C,read,_⟩ := c
  change raw R (trunk R (f.p.stateAt s) r) t = _ at e
  change n < owner R r at lt
  rw [←tip] at read
  rw [←show R.M.atIndex U 0 = r from tip] at lt e
  obtain ⟨i,lt',_⟩ := oldIndex facts (R5TRSibling.chain log) read (.inl rfl) e lt
  exact (R.M.zero i).not_gt lt'

theorem closedRead (v : Chosen G T.P ρ.mothers q) (tok : G.edge (tokens T.W T.F) Q τ)
    (hit : Site T q x u) (dom : (R5TRClosed.pool f).has u) :
    ∃ s b y z, u = record G s b ∧ Closed f s b ∧
      R5TRRestore.Aligned R T.D (stamp G σ) x y ∧ G.col y (R.S R.zero) = stop G ∧
      (D₀).Whole R (stop G) R.zero (R5TRClosed.key R (f.p.stateAt s) b) z ∧
      ∀ t, G.col y (R.S (R.S t)) = G.col z t := by
  obtain ⟨s,a,i,p,⟨j,e,l,key⟩,rfl⟩ := hit
  let b := R5TRClosedKeys.child R (f.p.stateAt s) a i
  have cl : Closed f s b := R5TRClosed.closedAt.mp dom
  obtain ⟨_,_,src⟩ := fromMother (v.1.1 _) e
  obtain ⟨E,B,log,tip⟩ := beginLog f cl
  let recd := mother G s b (data G 0 E B)
  have reg : RecordedAt f recd := ⟨s,0,E,B,by rw [tip],R5TRSibling.chain log⟩
  have nm : Copies f σ (mother G s a p) recd := by
    right
    rintro _ _ ⟨_,_,_,_,o,u,_,h,_⟩
    have w := (dataInj (motherInj u).2.2).1
    exact ((R.M.zero o).not_gt (h.trans_eq w.symm)).elim
  obtain ⟨y,w,_⟩ := (D₀).existsWhole R recd b (cropped R a (trunk R (f.p.stateAt s) a) i)
  obtain ⟨z,g,_⟩ := (D₀).existsWhole R (stop G) R.zero (R5TRClosed.key R (f.p.stateAt s) b)
  obtain ⟨t,h⟩ := closedBody facts cl src rfl l w g
  exact ⟨s,b,y,z,rfl,cl,aligned src (prev tok e) nm reg rfl l key w,t,g,h⟩

theorem closedStrict {b₀ : M.R} (v : Chosen G T.P ρ.mothers q) (tok : G.edge (tokens T.W T.F) Q τ)
    (l : (group T q b₀).has x) (r : (group T q b₀).has y) (win : (keys T q).alphabet.lt x y)
    (sx : Site T q x u) (sy : Site T q y w) (hx : (R5TRClosed.pool f).has u)
    (hy : (R5TRClosed.pool f).has w) : (R5TRClosed.pool f).lt u w := by
  obtain ⟨s,h,v₁,w₁,rx,cx,ax,zx,gx,ex⟩ := closedRead v tok sx hx
  obtain ⟨p,d,v₂,w₂,ry,cy,ay,zy,gy,ey⟩ := closedRead v tok sy hy
  obtain ⟨_,diff⟩ := win
  obtain ⟨_,_,w⟩ := R5TRRestore.wins (D:=T.D) (f:=f) l.1.1 ((same l).trans (same r).symm)
    diff (stamped T.W _) ax ay
  rw [rx,ry]
  apply (R5TRClosed.compareAt f cx cy).mpr
  apply R5TRRestore.before (f:=f) facts gx gy
  have op : (D₀).alphabet.has (G.col v₁ R.zero) := by rw [ax.1]; exact .inr ⟨_,.inl ⟨_,rfl,rfl⟩,rfl⟩
  have cl : (D₀).alphabet.has (G.col v₁ (R.S R.zero)) := by rw [zx]; exact .inl ⟨_,rfl,rfl⟩
  have h₀ := (trail (D:=D₀) R).mp (show (D₀).Lt v₁ v₂ from ⟨_,w⟩)
  have h₁ := (strip (D:=D₀) (U:=G.col v₁) (V:=G.col v₂) R (ax.1.trans ay.1.symm) op).mp h₀
  have h₂ := (strip (D:=D₀) (U:=fun n => G.col v₁ (R.S n)) (V:=fun n => G.col v₂ (R.S n)) R
    (zx.trans zy.symm) cl).mp h₁
  rw [trail R]
  simpa only [ex,ey] using h₂

abbrev pad (G : Ground M) (x : M.R) := G.pair x (G.numeral G.zero)

theorem closedPaid (hit : Occurs T q x p s a i) (cl : Closed f s B₀)
    (seed : R5TRClosedSelect.Seeded T (mother G s a p)) :
    GoodAt G (closed f) (pad G (record G s B₀)) := by
  obtain ⟨_,_,l,_⟩ := hit
  obtain ⟨_,L,U,A,log,e,j,base⟩ := seed
  obtain ⟨rfl,rfl,rfl⟩ := motherInj e
  obtain ⟨_,_,entry,res,_⟩ := rootAt (f:=f) facts s _ l
  have c := cl
  obtain ⟨_,cb,zb⟩ := cl
  obtain ⟨_,ca,za⟩ := log.1
  have cmp := (R5TRClosedStrict.rule facts (f.p.valid s) _ _ _ _ _ (R5TRClosedStrict.history facts log)
    entry res).2 ((R5TRNest.readAns facts ca).1 za) ((R5TRNest.readAns facts cb).1 zb)
  let b := R5TRClosedKeys.child R (f.p.stateAt s) (R.M.atIndex U L) i
  let y := pad G (record G s b)
  have first : G.col y G.zero = record G s b := (R5TRBooks.sides G _ _).1
  have mem : (closed f).has y := ⟨by rw [R5TRJoined.rootAt first]; exact R5TRClosed.closedAt.mpr c,
    _,_,_,first⟩
  have ch := (chosen T).choose_spec.1
  obtain ⟨_,_,_,eq⟩ := (ch.1.1 j).2
  have lt : (closed f).lt y (G.col (chosen T).choose j) := by
    change (R5TRClosed.pool f).lt (R5TRJoined.root G _) (R5TRJoined.root G _)
    rw [←base,R5TRJoined.rootAt first]
    exact (R5TRClosed.compareAt f c log.1).mpr cmp
  have cheap : (R5TRJoined.rate f T.W).lt y (G.col (chosen T).choose j) := by
    left
    have same := base.trans (R5TRJoined.rootAt eq)
    obtain ⟨rfl,h,_⟩ := motherInj same
    rw [costAt f first,costAt f eq,←h]
    have drop := dropAt facts (f.p.valid _) entry res
    rcases (R.M.zero L).eq_or_lt with e|l
    · rw [e]; exact drop
    exact drop.trans (R5TRPrice.history f facts log l le_rfl)
  exact R5TRPropagate.cheaper ch mem lt cheap (R5TRJoined.pool T.W facts).trans
end
end R5TRMixed
