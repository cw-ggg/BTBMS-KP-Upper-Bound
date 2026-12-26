import R5TRPhysicalCoverLog
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3200
namespace R5TRPhysicalCover
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRNest
open scoped R5WCode
noncomputable section
variable {M : Model} {G : Ground M} {W : Window G} {F : M.F}
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {f : Frame path R} (facts : Facts M)
variable {s L D i j n a E : M.N} {A B x y b : M.R}
local notation "D₀" => frozen W f facts
local notation "adr" => R.M.atIndex D
local notation "id₀" => idNum R D
variable {k : M.N} {q tok : M.R}
local notation "time" => event G (R.S k) false
local notation "pos₁" => R5TRBooks.pos f time
local notation "N" => R.S (R.S k)

/-- `a,i,j` are indices in one log. The cap closes at the sender `a`,
starting the genuine search at `i`, with `j` the common residual parent. -/
def Scene (W : Window G) (f : Frame path R) (facts : Facts M) (k : M.N)
    (x y b : M.R) (s r z : M.N) :=
  ∃ L D A i a E B j J H,
    Logged f x s L D A ∧ Logged f y s a E B ∧ Prefix R G a D E A B ∧
    r = R.M.atIndex D L ∧ z = R.M.atIndex D a ∧ j < a ∧ a ≤ i ∧ i < L ∧
    G.col A j = b ∧ R.S k < limit R (col f x) ∧ R5TRBooks.pos f (event G (R.S k) false) x = (R.S (R.S k)) ∧
    f.At s r (R.S k) (R.S (idNum R D i)) R.zero ∧ sees R r (R.M.atIndex D i) ∧
    Arrives R (f.p.stateAt s) (R.S (R.S k)) (R.M.atIndex D i) z ∧
    f.At s r (R.S (R.S k)) (R.S (idNum R D j)) J ∧ f.At s z (R5TRBooks.pos f (event G (R.S k) false) y) (R.S (idNum R D j)) H ∧
    runs R (f.p.stateAt s) (R.S (R.S k)) z (R.S R.zero) = R.S (R.M.atIndex D j) ∧
    (∀ n, n < R.S (idNum R D a) → G.col ((frozen W f facts).data (G.col x G.zero)) n =
      G.col ((frozen W f facts).data (G.col y G.zero)) n) ∧
    (∃ h p T, R5TRBooks.pos f (event G (R.S k) false) y ≤ h ∧ T ≠ R.zero ∧ f.At s z h p T ∧ InHeight R (R.pair z h) r) ∧
    ∃ n Y, Above R (f.p.stateAt s) r (R.S (R.S k)) z n Y

theorem scene (c : Chart G (axis W) (Update f) F)
    (p : SenderPath f k q tok x b y) (hx : M.upper x (domain W F f))
    (hy : M.upper y (domain W F f)) (ty : Tag f y (pos₁ y) b)
    {r z : M.N} {e g : M.R} (ex : G.col x G.zero = mother G s r e)
    (ey : G.col y G.zero = mother G s z g) : Scene W f facts k x y b s r z := by
  have bn : b ≠ absent G := fun eq => R5TRPrice.liveAncestor facts c hx hy p.earlier (eq ▸ ty)
  obtain ⟨s',L,D,A,i,l,hi,_,lt,old,seen,target,a,E,B,le,pre,my,travel⟩ := p
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (ex.symm.trans l.2.1)
  obtain ⟨_,rfl,rfl⟩ := motherInj (ey.symm.trans my)
  have bound := le.trans_lt hi
  have ly := atPrefix c hy pre my
  have src := ly.2.2
  rw [pre.1 _ le_rfl] at src
  obtain ⟨j,J,_,hj,sign,new,_⟩ := target.resolve_left (fun h => bn h.1)
  obtain ⟨j',H,h',sign',ent⟩ := ly.tag ty bn
  have tag := (pre.2 _ h').symm.trans sign'
  have same : j' = j := by
    have no : ¬(names W).lt b b := (namesPaid W).order.irrefl _ (memHead W F f c hy ty).2
    rcases lt_trichotomy j' j with h|h|h
    · exact (no (by simpa only [sign,tag] using
        (l.below c hx (hj.trans hi) (h'.trans bound)).mpr h)).elim
    · exact h
    exact (no (by simpa only [sign,tag] using
      (l.below c hx (h'.trans bound) (hj.trans hi)).mpr h)).elim
  subst j'
  unfold idNum at ent
  rw [pre.1 _ h'.le] at ent
  have cur := current_eq R facts src N
  rw [←finitePos f (R.S k) false y] at cur
  have hop := (R5TRNest.extend facts R _ _ _ _ _ _ _).2
    (R5TRNest.extend facts R _ _ _ a a a a).1 (cur.trans ent)
    (seesEarlier facts l.1 h' bound.le)
  have cut : pos₁ x = N := by
    rw [finitePos,index,min_eq_left]
    rw [congrFun R.s (R.S k)]; exact (R.M.next _ _).mpr lt
  obtain ⟨h,p,T,u,w,o,inside⟩ := retained facts c hx l h' bound src
  have below : pos₁ y ≤ h := by rw [finitePos]; exact (min_le_right _ _).trans u
  have low := (l.1.record facts).increasing facts _ _ h' bound.le
  exact ⟨L,D,A,i,a,E,B,j,J,H,l,ly,pre,rfl,rfl,h',le,hi,sign,lt,cut,old,seen,travel,new,
    (slot_of_column R facts src _).trans ent,hop,fun _ t => shared facts W l ly bound pre t,
    ⟨h,p,T,below,w,o,inside⟩,modelCover facts (f.p.valid _) l.2.2 lt old new low seen travel⟩
end
end R5TRPhysicalCover
