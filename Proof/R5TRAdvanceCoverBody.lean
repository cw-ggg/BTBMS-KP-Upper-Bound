import R5TRAdvanceSender
import R5TRPhysicalCoverBridge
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
variable {D : Frozen G}

/-- 插入位置取原发送者的词长，下一相复制发送者自身。 -/
theorem emptyInsert (facts : Facts M) (f : Frame path R) (dist len : M.N)
    (hu : Legal D U) (hv : Legal D V) (eq : G.col U R.zero = G.col V R.zero)
    (nil : ∀ i, G.col U (R.S i) = stop G) (pad : ∀ i, len ≤ i → G.col V i = stop G)
    (live : ∃ j, G.col V (R.S j) ≠ stop G) : Cover D R dist U V := by
  obtain ⟨w,hw,left,right⟩ := insertExists (f:=f) facts hv hv dist len
  have rise : D.Lt V w := by
    rcases (lexOrder D).tri _ _ hv hw with h|h|⟨k,_,lt⟩
    · exact h
    · obtain ⟨j,nz⟩ := live
      have c := right j
      rw [←h,pad _ (subtract facts R len j).1] at c
      have mem : D.alphabet.has (stop G) := by rw [←nil j]; exact hu _
      exact (nz ((reflectLetter D.alphabetPaid (shiftStrict (R:=R) facts D dist)
        (hv _) mem c (.inl ⟨_,rfl,rfl⟩)).1 rfl)).elim
    rcases lt_or_ge k len with a|a
    · rw [left k a] at lt
      exact (D.alphabetPaid.order.irrefl _ (hv _) lt).elim
    rw [pad k a] at lt
    exact (noBeforeStop D _ lt).elim
  obtain ⟨v,hv'⟩ := R5TRCursor.tabulate G (fun _ => V) (fun _ => Real.const _)
  obtain ⟨p,hp,hz⟩ := R5TRCursor.update G v G.zero w
  have init := (hz G.zero (G.ar.zero _)).trans (hv' _)
  have irr := (lexOrder D).irrefl _ hv
  refine ⟨len,V,p,G.succ G.zero,hv,irr,by rwa [init],by rwa [hp],?_,?_⟩
  · intro j bound
    rcases bound.eq_or_lt with rfl|lt
    · rwa [hp]
    have h : M.pred lessIndex j (G.succ G.zero) := by rwa [R.less]
    obtain rfl := (Words.beforeNext G h).resolve_left (G.ar.zero _)
    rwa [init]
  intro j lt
  have h : M.pred lessIndex j (G.succ G.zero) := by rwa [R.less]
  obtain rfl := (Words.beforeNext G h).resolve_left (G.ar.zero _)
  rw [init,hp]
  refine ⟨eq,fun k a => (left k a).symm,fun k => ⟨?_,right k⟩⟩
  rw [nil,pad _ (subtract facts R len k).1]
  exact .inl ⟨_,rfl,rfl⟩

theorem chosenTail (tr : (R5TRCursor.program a).Trace n s u)
    (real : a.L = R5TRLastWord.L f a.W facts)
    (h : Drop u n q tok t r x b) (p : Sender u q t r b x z y)
    (vy : Reads f a.D (K y ((atR) y)) V) : ∃ j, G.col V (R.S j) ≠ stop G := by
  obtain ⟨_,v,pick,k,rfl⟩ := R5TRAdvance.project tr h.adj.2.1 p.reach.2.2.1 p.reach.2.2.2
  have hy := pick.1.1 k
  have hw := pick.1.1 (G.succ k)
  have dy := u.r.sound.source _ hy.1.1
  have dw := u.r.sound.source _ hw.1.1
  have lt := pick.1.2 k
  change G.edge (R5TRBooks.compare a.W f a.L) (K _ ((atR) _)) (K _ ((atR) _)) at lt
  rw [real] at lt
  obtain ⟨W,read⟩ := R5TRLastWord.readExists a.D dw ((atR) (G.col v (G.succ k)))
  have diff := (R5TRLastWord.onReads facts read vy).mp
    ((R5TRLastWord.agreement facts a.writes dw dy (memHead _ _ _ a.writes dw hw.2)
      (memHead _ _ _ a.writes dy hy.2)).mp lt)
  obtain ⟨j,_,l⟩ := diff
  rcases R5TRTrack.view R j with rfl|⟨i,rfl⟩
  · have same := (R5TRLastWord.opening facts read).trans (R5TRLastWord.opening facts vy).symm
    rw [same] at l
    exact (a.D.alphabetPaid.order.irrefl _ (R5TRLastWord.mem vy _) l).elim
  exact ⟨i,fun e => noBeforeStop a.D _ (e ▸ l)⟩

open OneY.PairPTO OneY.PairPTO.Calibration GapStudy.ThreeSort.Arithmetic

theorem emptyBody (tr : (R5TRCursor.program a).Trace n s u)
    (real : a.L = R5TRLastWord.L f a.W facts)
    (h : Drop u n q tok t r x (absent G)) (p : Sender u q t r (absent G) x z y)
    (ex : G.col x G.zero = mother G l d₁ e) (ey : G.col y G.zero = mother G l d₂ g)
    (nil : trunk R (f.p.stateAt l) d₁ = R.zero)
    (ux : Reads f a.D (K x ((atR) x)) U) (vy : Reads f a.D (K y ((atR) y)) V) :
    Cover a.D R (sub R (program pr_number R d₁) (program pr_number R d₂)) U V := by
  have dx := u.r.sound.source _ h.hit.1.1
  have dy := u.r.sound.source _ (u.r.sound.prev _ h.adj.2.1 _ p.reach.2.2.1).1.1
  have empty := (h.hit.2.resolve_right (by
    rintro ⟨_,_,_,ref⟩
    exact notAbsent a.W (refMem a.writes ((domainAt _ _ _ _).mp dx).2 ref) rfl)).1
  obtain ⟨closed,s',b',d',v,src,_,body,tail⟩ := R5TRLastWord.exhausted facts dx ux empty
  have e' := (congrArg (fun z => G.col z G.zero) src).trans (aliasMother G _ _ _ _)
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (e'.symm.trans ex)
  have whole := R5TRPhysicalCover.whole facts dy ey vy
  refine emptyInsert facts f _ (program pr_length R (block f s' d₂ (col f y) ((atR) y)))
    (R5TRLastWord.mem ux) (R5TRLastWord.mem vy)
    ((R5TRLastWord.opening facts ux).trans (R5TRLastWord.opening facts vy).symm) ?_
    (fun _ le => a.D.padded f facts whole (by rw [R.less]; exact not_lt.mpr le))
    (chosenTail tr real h p vy)
  intro i
  rcases R5TRTrack.view R i with rfl|⟨k,rfl⟩
  · exact closed
  rw [tail]
  apply a.D.padded f facts body
  rw [nil,R.less]
  have size : program pr_length R R.zero = R.zero := by
    exact transfer facts R (((program_pr pr_length).comp Raw.PR.zero).eq Raw.PR.zero) (by
      intro w
      track_std
      rw [tapes_zero]; rfl) k
  rw [size,R.z]; exact not_lt.mpr (R.M.zero _)
end
end R5TRAdvanceCover
