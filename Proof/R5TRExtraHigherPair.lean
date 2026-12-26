import R5TRExtraHigherBlock
import R5TRExtraHigherPath
set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 6500
namespace R5TRExtraHigher
open scoped R5WCode
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame R5TRReadback
open R5TRHigher R5TRHigher.Join R5TRRegistration R5TRPropagate R5TRFibres R5TRTrack
open R5TRBooks (domain domainAt names namesPaid col notAbsent absent)
open R5TRExtraStart
open Port.R5TRAssembly (Start Program)
open Port.R5TRAdvance
open Port.R5TRBooks (memHead earlierName refMem)
open Core.R5TRPrice (Ancestor)
open Core.R5TRNest (Logged seesEarlier)
open Core.R5TRBooks (Tag)
open R5TRAdvance (Parent Aim pointed)
open R5TRAdvanceCover (RouteGoal PathAt Reached)
open Core.R5TRAdvanceCover (canReach readMother followed conserved)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {s : Stage G} {u : Program.State a s}
  {n : ℕ} {r t b x y v q tok z e A : M.R} {l D L i j k : M.N}
local notation "pg" => u.r.p
local notation "j₀" => u.r.p.cursor.atCut t x
local notation "j₁" => u.r.p.cursor.atCut r x
local notation "atR" => u.r.p.cursor.atCut r
local notation "K" => Table.key (G:=G)
open R5TRMixed (moved)
open R5TRLastWord (block readExists)
open R5TRSplit (owner)
variable {g : M.R} {X Y : M.N}
local notation "src" => G.col x G.zero = mother G l X e
local notation "dst" => G.col y G.zero = mother G l Y g
local notation "hx" => Drop u n q tok t r x b
local notation "row" => Port.R5TRAssembly.Page.row (pg) a r b

/-- 同一条实选路径也给出原生扫描的可达性。 -/
theorem sender (tr : (Port.R5TRCursor.program a).Trace n s u) (h : hx)
    (use : Used f x j₀ q z) (sel : G.edge (pg).marks r z) (pick : Chosen G a.P row v) :
    ∃ i, let y := G.col v i
         Along a (pg) r b x z y b ∧ ∃ l X Y e g,
         G.col x G.zero = mother G l X e ∧ G.col y G.zero = mother G l Y g ∧
         Reached f l (R.pair X j₁) z Y := by
  have target : ∃ l L D A j, Logged f x l L D A ∧
      (b = absent G ∨ j < L ∧ G.col A j = b ∧ Aim f l (R.pair (R.M.atIndex D L) j₁) (R.M.atIndex D j) z) := by
    by_cases no : b = absent G
    · obtain ⟨_,_,_,_,m⟩ := Port.R5TRNest.logged a.writes (u.r.sound.source _ h.hit.1.1)
      exact ⟨_,_,_,_,R.zero,m,.inl no⟩
    obtain ⟨_,_,_,_,_,m,here⟩ := goal h no use
    exact ⟨_,_,_,_,_,m,.inr here⟩
  obtain ⟨l,L,D,A,j,m,init⟩ := target
  obtain ⟨_,_,⟨_,_,B,_,_,xe,eq,_⟩,_⟩ := id use
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (m.2.1.symm.trans xe)
  have start : PathAt f l (R.pair (R.M.atIndex D L) j₁) B z :=
    ⟨B,_,_,eq,(R5TRAdvanceCover.extend facts R _ _ B B B B B).1⟩
  obtain ⟨i,walk,Y,g,k,ey,way⟩ := findReach tr h use sel pick m init start
  exact ⟨i,walk,l,_,Y,_,g,m.2.1,ey,B,_,k,eq,way⟩

/-- 在同一右切，扫描结果恰好是发送列游标之后的余段。 -/
theorem remainder (h : hx) (mark : G.edge (pg).marks r y) (anc : Ancestor f x y)
    (ex : src) (ey : dst) : Rest R X Y (col f x) (col f y) j₁ ((atR) y) := by
  obtain ⟨c,m,_⟩ := h.event
  have item := (u.r.sound.prev _ h.adj.2.1 _ mark).1
  have eq := conserved m h item anc ex ey rfl
  rw [u.r.cursor x,u.r.cursor y] at eq
  have ep := R5TRBoundary.endpoints R facts (owner R Y)
    (sub R (program pr_number R X) (program pr_number R Y)) (col f x) (col f y) j₁ ((atR) y) R.zero
  exact (ep.1 (length h).1 (not_lt.mpr (length h).2)).trans (eq.symm.trans ep.2.1)

theorem raw (h : hx) (use : Used f x j₀ q z) (p : Along a (pg) r b x z y b)
    (eq : Same a (pg) r b x y) (ex : src) (ey : dst) (way : Reached f l (R.pair X j₁) z Y) :
    Before R (block f l X (col f x) j₁) (moved R Y X (block f l Y (col f y) ((atR) y))) := by
  have dx := u.r.sound.source _ h.hit.1.1
  have dy := u.r.sound.source _ (u.r.sound.prev _ h.adj.2.1 _ p.2.2.1).1.1
  have cx := exactColumn (a:=a) dx ex
  have cy := exactColumn (a:=a) dy ey
  have rest := remainder h p.2.2.1 p.2.1 ex ey
  obtain ⟨m₀,d₀,k,ez,path⟩ := way
  obtain ⟨_,_,⟨_,_,_,_,_,xEq,zEq,q₀,H,old,res⟩,_⟩ := use
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (ex.symm.trans xEq)
  obtain ⟨_,rfl,rfl⟩ := motherInj (ez.symm.trans zEq)
  have num := resolveNumber facts res
  rw [←num] at old res
  rw [h.step] at path rest ⊢
  rcases eq with ⟨rfl,_⟩|⟨_,_,_,_,_,_,_,_,_,x',y',hit,_,_,vis,_⟩
  · have empty := (h.hit.2.resolve_right (by
      rintro ⟨_,_,_,ref⟩
      exact notAbsent a.W (refMem a.writes ((domainAt _ _ _ _).mp dx).2 ref) rfl)).1
    rw [h.step] at empty
    exact model (q:=R.zero) (J:=R.zero) facts (f.p.valid _) cx cy old
      (.inl ((slot_of_column R facts cx _).trans empty)) res path rest
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (ex.symm.trans x')
  obtain ⟨_,rfl,rfl⟩ := motherInj (ey.symm.trans y')
  rw [h.step] at hit
  exact model facts (f.p.valid _) cx cy old (.inr ⟨hit,R5TRAdvanceCover.smaller facts vis⟩) res path rest

/-- 严格行序与严格价格都在刚才找到的坐标上。 -/
theorem charge (tr : (Port.R5TRCursor.program a).Trace n s u)
    (real : a.L = Core.R5TRLastWord.L f a.W facts) (paid : a.P = R5TRPrice.price f a.W a.F a.w)
    (token : G.edge (tokens a.W a.F) q tok) (fam : (pg).Family r q)
    (h : hx) (pick : Chosen G a.P row v) : ∃ i, (row).lt x (G.col v i) ∧ a.P.lt x (G.col v i) := by
  obtain ⟨z,_,use,sel,_⟩ := used u.r.sound h.adj.2.1 token fam (u.r.sound.source _ h.old.1.1) h.old.2
  obtain ⟨i,p,l,X,Y,_,_,ex,ey,way⟩ := sender tr h use sel pick
  have hy := pick.1.1 i
  have anc := p.2.1
  have cmp := raw h use p (same tr real h.adj.2.1 h.hit hy anc) ex ey way
  refine ⟨i,?_,by rw [paid]; exact anc.priceLt facts a.W a.F a.w⟩
  have dx := u.r.sound.source _ h.hit.1.1
  have dy := u.r.sound.source _ hy.1.1
  obtain ⟨c,m,_⟩ := h.event
  have skip (w) (hw : (pg).XAt r w) : program pr_skip R (col f w) ≤ (atR) w := by
    rw [←starts R facts]
    exact (min_le_right _ _).trans (m.tracks.range _ _ h.adj.2.1 hw).1
  obtain ⟨_,ux⟩ := readExists a.D dx j₁
  obtain ⟨_,vy⟩ := readExists a.D dy ((atR) (G.col v i))
  have lt := blockLt (a:=a) anc dx dy ex ey (skip _ h.hit.1) (skip _ hy.1) cmp ux vy
  change G.edge (Core.R5TRBooks.compare a.W f a.L) (K x j₁) (K (G.col v i) ((atR) (G.col v i)))
  rw [real]
  exact (Port.R5TRLastWord.agreement facts a.writes dx dy (memHead _ _ _ a.writes dx h.hit.2)
    (memHead _ _ _ a.writes dy hy.2)).mpr ((Core.R5TRLastWord.onReads facts ux vy).mpr lt)
end
end R5TRExtraHigher
