import R5TRAdvanceCoverUp
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
namespace R5TRAdvanceCover
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame R5TRReadback
open R5TRAssembly R5TRHigher R5TRHigher.Join R5TRBooks R5TRRegistration R5TRPropagate
open R5TRFibres R5TRPrice
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {s : Stage G} {u : Program.State a s} {J : Program a}
  {n : ℕ} {p d : Page G} {r t b x y v q tok : M.R}
open scoped R5WCode
open R5TRTrack
variable {z : M.R}
local notation "pg" => u.r.p
local notation "j₀" => u.r.p.cursor.atCut t x
local notation "atR" => u.r.p.cursor.atCut r
local notation "K" => Table.key (G:=G)
open R5TRAdvance (Sender Drop)
open R5TRLastWord (Reads block trunk)
variable {l d₁ d₂ i j : M.N} {e g U V : M.R}
open R5TRPhysicalCover
open R5TRNest (Logged atPrefix)
local notation "E₀" => f.p.stateAt l
local notation "dist" => sub R (program pr_number R d₁) (program pr_number R d₂)
local notation "X₀" => block f l d₁ (col f x) ((atR) x)
local notation "Y₀" => block f l d₂ (col f y) ((atR) y)
local notation "cap₀" => capped R E₀ d₁ ((atR) x) d₂
local notation "ok" => Scans R E₀ d₁ d₂ (col f x) ((atR) x) ((atR) y)
local notation "src" => G.col x G.zero = mother G l d₁ e
local notation "dst" => G.col y G.zero = mother G l d₂ g
local notation "hx" => Drop u n q tok t r x b
local notation "hy" => Sender u q t r b x z y
local notation "dx" => M.upper x (domain a.W a.F f)
local notation "dy" => M.upper y (domain a.W a.F f)
local notation "Q" => R.pair d₁ ((atR) x)
local notation "orig" => original R E₀ d₁ ((atR) x) d₂ (col f x)

/-- 真祖先与实选发送者要经过同一条原生路径。 -/
def Reached (f : Frame path R) (l Q₀ : M.N) (z : M.R) (d : M.N) :=
  ∃ m e k, G.col z G.zero = mother G l m e ∧ R5TRAdvance.Native.runs R (f.p.stateAt l) Q₀ m k = R.S d

open Encodable Denumerable OneY.PairPTO OneY.PairPTO.Calibration GapStudy.ThreeSort.Arithmetic
open R5TRNest (sees)

theorem smaller (facts : Facts M) {r a : M.N} (v : sees R r a) :
    program pr_number R a < program pr_number R r := by
  have h := transfer facts R (P:=fun B z => sees B (B.left z) (B.right z) →
    program pr_number B (B.right z) < program pr_number B (B.left z))
    (by unfold sees; track_pr) (by
      intro z
      unfold sees
      track_std
      simp only [some_iff,encode_nat]
      intro u
      exact BTBMS.ColAddr.resolve_lt (R5TRNest.res.mp u)) (R.pair r a)
  rw [R.left_pair,R.right_pair] at h; exact h v

theorem realUp (h : hx) (p : hy) (ex : src) (ey : dst) (way : Reached f l Q z d₂) :
    orig ≠ R.zero ∧ original R cap₀ d₁ ((atR) x) d₂ (col f x) = orig ∧
      ∃ i Y, R5TRPhysicalCover.Above R E₀ d₁ ((atR) x) d₂ i Y := by
  have v := u.r.sound.source _ (u.r.sound.prev _ h.adj.2.1 _ p.reach.2.2.1).1.1
  obtain ⟨cx,_,⟨_,_,_,_,inc⟩,_⟩ := host (a:=a) (u.r.sound.source _ h.hit.1.1) v p.reach.2.1 ex ey
  obtain ⟨m₀,d₀,k,ez,path⟩ := way
  obtain ⟨_,zEq,⟨_,_,_,_,_,_,xEq,eq,_,q₀,H,old,res⟩,_⟩ := p.source
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (ex.symm.trans xEq)
  obtain ⟨_,rfl,rfl⟩ := motherInj (ez.symm.trans (zEq.trans eq))
  have num := resolveNumber facts res
  rw [←num] at old res
  rw [h.step] at path ⊢
  rcases p.common with ⟨rfl,_⟩|⟨_,_,_,_,_,_,_,_,_,x',y',hit,_,_,vis,_⟩
  · have empty := (h.hit.2.resolve_right (by
      rintro ⟨_,_,_,ref⟩
      exact notAbsent a.W (refMem a.writes ((domainAt _ _ _ _).mp (u.r.sound.source _ h.hit.1.1)).2 ref) rfl)).1
    rw [h.step] at empty
    exact ascend (q:=R.zero) (J:=R.zero) facts (f.p.valid _) cx inc old
      (.inl ((slot_of_column R facts cx _).trans empty)) res path
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (ex.symm.trans x')
  obtain ⟨_,rfl,rfl⟩ := motherInj (ey.symm.trans y')
  rw [h.step] at hit
  exact ascend facts (f.p.valid _) cx inc old (.inr ⟨hit,smaller facts vis⟩) res path
end
end R5TRAdvanceCover
