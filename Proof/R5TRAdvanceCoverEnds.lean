import R5TRAdvanceCoverWalk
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
local notation "Q" => R.pair d₁ ((atR) x)
local notation "orig" => original R E₀ d₁ ((atR) x) d₂ (col f x)
open R5TRAdvance (Respond Along Hop)
local notation "fit" => (fun j => R5TRAdvance.Native.Fits R (col f x) ((atR) x) (col f y) j d₂ d₁)

/-- 同一母列的相邻两个前缀决定实际根游标。 -/
theorem readSender (h : hx) (p : hy) (ex : src) (ey : dst)
    (way : Reached f l Q z d₂) (lo : fit ((atR) y))
    (hi : (atR) y < program pr_count R (col f y) → ¬fit (R.S ((atR) y))) :
    ok ∧ ∃ i Y, R5TRPhysicalCover.Above R E₀ d₁ ((atR) x) d₂ i Y := by
  obtain ⟨nonempty,same,up⟩ := realUp h p ex ey way
  have dy := u.r.sound.source _ (u.r.sound.prev _ h.adj.2.1 _ p.reach.2.2.1).1.1
  have colY := R5TRAdvance.exactColumn (a:=a) dy ey
  exact ⟨same.trans (readTest R facts _ _ _ _ _ _ _ colY lo hi nonempty),up⟩

/-- 无父行若在原路径上到达了发送者，则其全前缀不能被消耗。 -/
theorem absentBarrier (h : hx) (p : hy) (ex : src) (ey : dst) (way : Reached f l Q z d₂)
    (out : b = absent G) : ¬fit ((atR) y) := by
  intro lo
  have endY := (p.common.resolve_right (fun z => z.1 out)).2.2.1
  exact present h p ex ey (readSender h p ex ey way lo (fun lt =>
    ((lt_irrefl _ (lt_of_lt_of_eq lt endY.symm)).elim))).1 out

/-- 相邻两个实前缀检查，取一次真实的游标轨迹即可。 -/
def Adjacent (u : Program.State a s) (n : ℕ) (q tok r x y : M.R) (d₁ d₂ : M.N) :=
  ∃ c, R5TRCursor.Made a n s u c ∧ c.right (c.boundary r) = r ∧
  ∀ k, limit R (col f y) ≤ k → k < program pr_count R (col f y) →
    (R.S k = u.r.p.cursor.atCut r y ∨ k = u.r.p.cursor.atCut r y) →
    (R5TRAdvance.Native.Fits R (col f x) (u.r.p.cursor.atCut r x) (col f y) (R.S k) d₂ d₁ ↔
      (u.r.run c (G.pair q tok)).Stamp (a.B (G.pair q tok)) r y k)

open R5TRAdvance (length exactColumn)

theorem bounds (h : hx) (mark : G.edge (pg).marks r y) (ey : dst)
    (test : Adjacent u n q tok r x y d₁ d₂) :
    fit ((atR) y) ∧ ((atR) y < program pr_count R (col f y) → ¬fit (R.S ((atR) y))) := by
  obtain ⟨g,v,_,pair⟩ := test
  have hr := h.adj.2.1
  have memberY := (u.r.sound.prev _ hr _ mark).1
  have raw := exactColumn (a:=a) (u.r.sound.source _ memberY.1) ey
  have lo := (v.tracks.range _ _ hr memberY).1
  have pass := (v.prefixes (G.pair q tok)).passed r y hr memberY
  have count : (pg).cursor.atCut r y ≤ program pr_count R (col f y) := by
    by_contra! bad
    obtain ⟨k,H,f'⟩ := R5TRCursor.slotBelow facts (bad.trans_le (v.tracks.range _ _ hr memberY).2)
    have e' := rowLength f facts raw ((slot_of_column R facts raw _).trans f')
    rw [R.less] at e'
    exact (lt_irrefl _ e')
  constructor
  · rcases lo.eq_or_lt with eq|lt
    · rw [←eq]
      exact R5TRAdvance.Native.initial R facts _ _ _ _ _ (length h).1 (length h).2
    obtain ⟨k,rk⟩ := (G.ar.pred ((pg).cursor.atCut r y)).resolve_left (by
      intro h; rw [h,f.p.zero,R.z] at lt; exact (R.M.zero _).not_gt lt)
    rw [f.p.succ] at rk
    have prev : k < (pg).cursor.atCut r y := by rw [←rk,R.s]; exact R.M.lt_next _
    have bound : limit R (col f y) ≤ k := by
      rw [←rk,R.s] at lt; exact R.M.lt_next_iff.mp lt
    have covered := (pair k bound (prev.trans_le count) (.inl rk)).mpr
      (((pass k).mp prev).resolve_left (not_lt.mpr bound)).2
    rwa [rk] at covered
  intro endAt yes
  exact lt_irrefl _ ((pass _).mpr (.inr ⟨lo,(pair _ lo endAt (.inr rfl)).mp yes⟩))

theorem aligned (h : hx) (p : hy) (ex : src) (ey : dst)
    (way : Reached f l Q z d₂) (test : Adjacent u n q tok r x y d₁ d₂)
    (ux : Reads f a.D (K x ((atR) x)) U) (vy : Reads f a.D (K y ((atR) y)) V) :
    Cover a.D R dist U V := by
  obtain ⟨lo,hi⟩ := bounds h p.reach.2.2.1 ey test
  obtain ⟨scan,_,_,up⟩ := readSender h p ex ey way lo hi
  exact cover h p ex ey scan up ux vy
end
end R5TRAdvanceCover
