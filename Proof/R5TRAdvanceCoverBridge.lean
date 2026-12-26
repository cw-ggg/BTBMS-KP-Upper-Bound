import R5TRAdvanceCoverBody
import R5TRAdvanceCoverModel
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

/-- 发送者本身是实写列，故日志长度为正，真祖先必有包含原列的实槽。 -/
theorem host (d : dx) (v : dy) (anc : Ancestor f x y) (ex : src) (ey : dst) :
    program pr_column R (R.pair E₀ d₁) = R.S (col f x) ∧
    program pr_column R (R.pair E₀ d₂) = R.S (col f y) ∧
    (∃ i p H, f.At l d₂ i p H ∧ InHeight R (R.pair d₂ i) d₁) ∧
    ∃ I D A, Logged f y l I D A ∧ d₂ = R.M.atIndex D I ∧ R.zero < I := by
  obtain ⟨s',L,D,A,I,F,B,xx,log,lt,pre,yy⟩ := anc
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (xx.symm.trans ex)
  obtain ⟨_,rfl,rfl⟩ := motherInj (yy.symm.trans ey)
  have lx := atPrefix a.writes d (i:=L) (D:=D) (A:=A) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ xx
  have ly := atPrefix a.writes v pre yy
  have pos : R.zero < I := by
    obtain ⟨_,β,hβ,w⟩ := (domainAt _ _ _ _).mp v
    rw [yy] at w
    obtain ⟨_,_,⟨_,i,_,_,_,_,_,eq,_⟩,_⟩ := (chartAt a.writes hβ).mp w
    rw [(dataInj (motherInj eq).2.2).1,R.z]
    exact (R.M.zero i).trans_lt (R.M.lt_next _)
  have colY := ly.2.2
  rw [pre.1 _ le_rfl] at colY
  obtain ⟨i,p,H,_,_,h,g⟩ := retained facts a.writes d lx pos lt colY
  exact ⟨lx.2.2,colY,⟨_,_,_,h,g⟩,I,F,B,ly,(pre.1 _ le_rfl).symm,pos⟩

theorem ends (h : hx)
    (colX : program pr_column R (R.pair E₀ d₁) = R.S (col f x)) :
    R.zero < (atR) x ∧ (atR) x ≤ program pr_count R (col f x) := by
  obtain ⟨k,H,slot,_⟩ := h.old.2.resolve_left (fun z => notAbsent a.W (stamped a.W _) z.2)
  have atX : f.At l d₁ j₀ k H := (slot_of_column R facts colX _).trans slot
  have bound := rowLength f facts colX atX
  rw [R.less] at bound
  rw [h.step,R.s,R.z]
  exact ⟨(R.M.zero _).trans_lt (R.M.lt_next _),(R.M.next _ _).mpr bound⟩

theorem steps (h : hx) (p : hy) (ex : src) (ey : dst) (scan : ok) :
    (∃ i k H, (atR) y ≤ i ∧ f.At l d₂ i k H ∧ InHeight R (R.pair d₂ i) d₁) ∧
    ∃ w, Fits R X₀ Y₀ w ∧ ∀ n, Steps R cap₀ d₂ ((atR) y) dist (program pr_size R w) Y₀ n := by
  have v := u.r.sound.source _ (u.r.sound.prev _ h.adj.2.1 _ p.reach.2.2.1).1.1
  obtain ⟨cx,cy,⟨i,k,H,f₀,inside⟩,_⟩ := host (a:=a) (u.r.sound.source _ h.hit.1.1) v p.reach.2.1 ex ey
  obtain ⟨pos,bound⟩ := ends h cx
  obtain ⟨le,trace⟩ := highSteps facts (f.p.valid _) cx cy inside pos bound scan
    (R5TRLastWord.untilAt R (R5TRLastWord.levelAt R E₀ d₁) (R.right d₁)
      (R5TRSplit.parentAt R (R5TRLastWord.levelAt R E₀ d₁) (R.right d₁))) (trunk R E₀ d₂)
  exact ⟨⟨i,k,H,le,f₀,inside⟩,trace⟩

theorem present (h : hx) (p : hy) (ex : src) (ey : dst) (scan : ok) : b ≠ absent G := by
  intro bad
  obtain ⟨⟨i,k,H,le,hit,_⟩,_⟩ := steps h p ex ey scan
  have v := u.r.sound.source _ (u.r.sound.prev _ h.adj.2.1 _ p.reach.2.2.1).1.1
  have cy := (host (a:=a) (u.r.sound.source _ h.hit.1.1) v p.reach.2.1 ex ey).2.1
  have bound := rowLength f facts cy hit
  rw [R.less] at bound
  have out := (p.common.resolve_right fun z => z.1 bad).2.2.1
  rw [out] at le
  exact bound.not_ge le

/-- 正段游标都已越过第一切。只在已实选发送者处读取旧号。 -/
theorem support (h : hx) (p : hy) (ex : src) (ey : dst) :
    ∃ I D A, Logged f y l I D A ∧ Support R I D d₂ Y₀ := by
  have prev := (u.r.sound.prev _ h.adj.2.1 _ p.reach.2.2.1).1
  have v := u.r.sound.source _ prev.1
  obtain ⟨_,_,_,I,D,A,ly,addr,pos⟩ := host (a:=a) (u.r.sound.source _ h.hit.1.1) v p.reach.2.1 ex ey
  obtain ⟨c,made,_⟩ := h.event
  have skip : program pr_skip R (col f y) ≤ (atR) y := by
    rw [←starts R facts]
    refine (min_le_right _ _).trans ?_
    exact Run.lower (u.r.clock c b (made.prefixes b)) h.adj.2.1 ((u.r.dom c b _ _).mpr prev)
  refine ⟨I,D,A,ly,?_⟩
  rw [addr]
  intro t n read old
  obtain ⟨i,lt,eq,_⟩ := R5TRCapSupport.blockIndex facts ly.1 pos ly.2.2 skip read old
  exact ⟨i,lt,eq⟩

variable {N Y : M.N}
local notation "P" => R5TRPhysicalCover.phase R cap₀ d₂ ((atR) y)

theorem strictPhase (h : hx) (p : hy) (ex : src) (ey : dst) (scan : ok)
    (up : R5TRPhysicalCover.Above R E₀ d₁ ((atR) x) d₂ N Y) : Before R Y₀ (P N) := by
  obtain ⟨⟨_,_,_,le,cellY,inc⟩,_⟩ := steps h p ex ey scan
  have v := u.r.sound.source _ (u.r.sound.prev _ h.adj.2.1 _ p.reach.2.2.1).1.1
  have cy := (host (a:=a) (u.r.sound.source _ h.hit.1.1) v p.reach.2.1 ex ey).2.1
  obtain ⟨_,_,_,_,_,_,_,_,xx,yy,cellX,_⟩ :=
    (p.common.resolve_left (fun e => present h p ex ey scan e.1)).2
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (ex.symm.trans xx)
  obtain ⟨_,rfl,rfl⟩ := motherInj (ey.symm.trans yy)
  rw [h.step] at cellX up ⊢
  obtain ⟨_,_,sl⟩ := R5TRCapSlice.terminalCut facts cy cellY le inc cellX up.1
  exact cancel facts up.2 (sl.slice facts) (((R5TRLastWord.measure R facts _ _ _ R.zero).2.2.1).trans
    (openingPhase facts R _ _ _ _).symm)

/-- 从高层数码读数到原键上的覆盖，插入位置在所有相位固定。 -/
theorem cover (h : hx) (p : hy) (ex : src) (ey : dst) (scan : ok)
    (up : R5TRPhysicalCover.Above R E₀ d₁ ((atR) x) d₂ N Y)
    (ux : Reads f a.D (K x ((atR) x)) U) (vy : Reads f a.D (K y ((atR) y)) V) :
    Cover a.D R dist U V := by
  have d := u.r.sound.source _ h.hit.1.1
  have v := u.r.sound.source _ (u.r.sound.prev _ h.adj.2.1 _ p.reach.2.2.1).1.1
  obtain ⟨_,w,fit,stages⟩ := steps h p ex ey scan
  obtain ⟨I,D,A,ly,old⟩ := support h p ex ey
  have st := stages N
  have lt := strictPhase h p ex ey scan up
  have backed : Backed R I D d₂ Y₀ (P N) := by
    intro t i j u₁ u₂ small early
    obtain ⟨m,o,h₁⟩ := old t i u₁ (small.trans early)
    obtain ⟨k,origin⟩ := st.reuse (f:=f) facts early ⟨t,u₂⟩
    obtain ⟨n,q,h₂⟩ := old k j origin early
    exact ⟨m,n,o,q,h₁,h₂⟩
  obtain ⟨Z,read⟩ := series (f:=f) a.D (G.col y G.zero) cap₀ d₂ ((atR) y)
  have wholeY := whole facts v ey vy
  have start : ¬a.D.Lt V (G.col Z G.zero) := by
    rw [Ground.zero,f.p.zero]; exact beginning (f:=f) wholeY (read _) st.1
  have last := ending facts a.writes v ly wholeY (read N) lt backed
  refine p.reach.2.1.fitCover facts a.writes v ex ey (whole facts d ex ux) wholeY
    (aligns facts fit) start last ?_ ?_
  · intro i _ j
    rw [read]; exact a.D.letterMem ..
  intro i hi
  rw [Ground.succ,f.p.succ]
  refine ⟨(R5TRLastWord.opening facts ux).trans (R5TRLastWord.start f (read _)
    (openingPhase facts R _ _ _ _)).symm,fun _ l => R5TRLastWord.rawEq f wholeY (read _) ((st.2 _ hi).1 _ l),
    fun j => move (f:=f) facts (read _) (read _) ((st.2 _ hi).2 j)⟩
end
end R5TRAdvanceCover
