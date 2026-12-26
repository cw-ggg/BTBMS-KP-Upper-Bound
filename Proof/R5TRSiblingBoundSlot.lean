import R5TRSiblingBoundPair
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
namespace R5TRSiblingBound
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRAssembly
open R5TRAssembly.Request (allSlots)
open R5WCode Encodable Denumerable
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {facts : Facts M} {a : Start f facts} {r : Span a} {q tok d e : M.R} {s b u j : M.N}
  {X : Type} {Γ : Ctx M X} {x y z p α β : M.R} {k l i : M.N}
open R5TRSibling R5TRLastWord
open OmegaY.PTO.Gap.SetTree (Term)
local notation "Q" => allSlots G q
local notation "σ" => G.pair Q tok
local notation "B" => Pools.row (R5TRSibling.pool a) q
local notation "O" => Pools.row (Request.pool a) q
local notation "D" => dictionary a.W f facts
variable {c : M.N} {w v : M.R}

/-- The original chart accepts precisely this one-step extension. The
prior write is supplied by the same token at this mother's coordinate. -/
theorem oldIssue (sign : G.edge (tokens a.W a.F) Q tok)
    (eq : G.col (G.col q i) G.zero = mother G s b d)
    (src : program pr_column R (R.pair (f.p.stateAt s) u) = R.S c)
    (g : Grow f (stamp G σ) (mother G s b d) (mother G s u e)) :
    (O).has (name G s u (limit R c) e) := by
  obtain ⟨β,⟨hb,t⟩,lt⟩ := ((tokenAt _ _ _ _).mp sign).1 (G.pack i G.zero)
  rw [Request.motherAt,Ground.pack,G.ar.raw.left_pair,eq] at t
  rw [Request.poolAt,actualBottom facts a.writes _ sign,aliasMother]
  exact ⟨⟨_,_,_,_,rfl,src⟩,(chartAt a.writes (stamped a.W _)).mpr
    ⟨_,(table_iff f _).mpr (chartRegistered a.writes hb t),g,.inr ⟨_,t,hb,lt⟩⟩⟩

/-- The certificate uses the original dictionary on the proposed witness.
The entered slot and the physical return are both explicit. -/
def SlotBetween (a : Start f facts) (q tok w v : M.R) :=
  ∃ i s b d j k H u c e p,
    G.col (G.col q i) G.zero = mother G s b d ∧ f.At s b j k H ∧ InHeight R (R.pair b j) u ∧
    program pr_column R (R.pair (f.p.stateAt s) u) = R.S c ∧
    Grow f (stamp G (G.pair (allSlots G q) tok)) (mother G s b d) (mother G s u e) ∧
    a.D.Whole R (mother G s u e) u (block f s u c (program pr_skip R c)) p ∧
    ¬ a.D.Lt p v ∧ ¬ a.D.Lt w p

theorem slot_iff (ch : Chosen G a.P r.mothers q) (sign : G.edge (tokens a.W a.F) Q tok)
    (hx : Reads f D (firstKey f x) w) (hy : Reads f D (firstKey f y) v) :
    (∃ p, (O).has p ∧ ¬(B).lt p y ∧ ¬(B).lt x p) ↔ SlotBetween a q tok w v := by
  have spelling {s u c : M.N} {e p : M.R} (h : (O).has (name G s u (limit R c) e))
      (src : program pr_column R (R.pair (f.p.stateAt s) u) = R.S c)
      (b : a.D.Whole R (mother G s u e) u (block f s u c (program pr_skip R c)) p) :
      Reads f D (firstKey f (name G s u (limit R c) e)) p := by
    rw [Request.poolAt,actualBottom facts a.writes _ sign] at h
    obtain ⟨_,_,_,eq,t⟩ := R5TRBooks.source f h.1
    have l := R.succ_injective ((show R.S c = R.S (col f (name G s u (limit R c) e)) from by
      obtain ⟨rfl,rfl,_,rfl⟩ := nameInj eq
      exact src.symm.trans t))
    apply (originalRead ((domainAt ..).mpr ⟨h.1,_,stamped _ _,h.2⟩) _).mpr
    rw [←l]
    exact (onSource rfl src).mpr b
  constructor
  · rintro ⟨p,hp,lo,hi⟩
    obtain ⟨i,s,b,d,j,k,H,u,c,e,_,_,_,eq,_,atB,inside,rfl,src,_,grow,_⟩ :=
      R5TRLater.strictReceipt ch hp sign
    obtain ⟨p,r,_⟩ := a.D.existsWhole R (mother G s u e) u (block f s u c (program pr_skip R c))
    have g := spelling hp src r
    exact ⟨i,s,b,d,j,k,H,u,c,e,p,eq,atB,inside,src,grow,r,
      fun p => lo ((comparison g hy).mpr p),fun p => hi ((comparison hx g).mpr p)⟩
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,eq,_,_,src,grow,t,lo,hi⟩
  have h := oldIssue sign eq src grow
  have g := spelling h src t
  exact ⟨_,h,fun p => lo ((comparison g hy).mp p),fun p => hi ((comparison hx g).mp p)⟩
end
end R5TRSiblingBound
