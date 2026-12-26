import R5TRRestoreCrop
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TRRestore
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

open R5TRNeighbors
open R5TRPropagate (event limit Table)
variable {f} {tok u v γ α β : M.R}

variable (facts : Facts M)
local notation "A" => frozen W f facts

/-- Every parent below the new root is either inherited at the same
physical number, or is the newly stamped mother herself. -/
def Names (f : Frame path R) (γ p u : M.R) (a : M.N) := ∀ k β, Ref f u k β →
  (k < owner R a ∧ Ref f p k β) ∨ k = owner R a ∧ β = γ

theorem classifyName (c : Chart G (axis W) (Update f) F)
    (prev : ∃ β, Past W F p β ∧ (axis W).lt β γ) (mem : (axis W).has γ)
    (e : Names f γ p u a) (l : Ref f u k β) :
    Match A γ (tint A R p a i k) (leading G (G.col ((A).data u) k)) := by
  have read : Query W f u k (G.col ((A).data u) k) :=
    ((binary_family G (allLow W f)).choose_spec _ _).mp ((A).single u).choose_spec.1 k
  obtain ⟨tag,⟨h,w⟩,lt⟩ := prev
  unfold tint
  rcases e k β l with ⟨low,r⟩|⟨rfl,rfl⟩
  · have a := R5TRBooks.refMem c ⟨tag,h,w⟩ r
    rw [if_pos low,R5TRLastWord.query facts c ⟨tag,h,w⟩ r,(querySingle W f facts u k).unique read (.inl ⟨l,a⟩)]
    apply Match.old β a
    obtain ⟨_,_,_,_,j,rfl,_,lj,_,rfl⟩ := r
    have ord := R5TRBooks.sorted c tag h _ _ _ _ w j lj
    exact ord.2.1.elim (fun eq => eq.symm ▸ lt) (fun t => (axisPaid W).order.trans _ _ _ a h mem t lt)
  rw [if_neg (lt_irrefl _),zeroOffset (f:=f) facts,(querySingle W f facts u _).unique read (.inl ⟨l,mem⟩)]
  exact .host

theorem letter (c : Chart G (axis W) (Update f) F)
    (prev : ∃ β, Past W F p β ∧ (axis W).lt β γ) (mem : (axis W).has γ)
    (e : Names f γ p u a) (src : f.At s a j k H) (h : i < count R a H)
    (key : Key A R p a H (root R a H i) (root R a H (R.S i)) x)
    (reg : Registered f u) (eq : ∃ d, u = mother G s (addrAt R a j H i) d)
    (word : (A).Whole R u (addrAt R a j H i) (cropped R a H i) y) (t : M.N) :
    Paired A γ (G.col x (index R (top R (body R a H i) = R.zero) t)) (G.col y (R.S t)) := by
  have same := crop facts src h t
  rcases view R (raw R (cropped R a H i) (R.S t)) with z|⟨m,g⟩
  · rw [rawZero f facts key (same.trans z),R5TRLastWord.close f word z]
    exact .nil
  rcases view R m with rfl|⟨n,rfl⟩
  · rw [rawOne f facts key (same.trans g),R5TRLastWord.start f word g]
    exact .more .nil
  rw [pigmentAt f facts (key _) (same.trans g)]
  by_cases l : n < owner R (addrAt R a j H i)
  · rw [R5TRLastWord.earlier f facts word g l]
    obtain ⟨d,rfl⟩ := eq
    obtain ⟨_,L,U,B,log,eq⟩ := reg
    obtain ⟨rfl,addr,rfl⟩ := motherInj eq
    rw [addr] at l
    obtain ⟨o,b,eq',_⟩ := childIndex facts log src h addr.symm g l
    exact .more (.more (classifyName facts c prev mem e ⟨s,L,U,B,o,eq,log,b,eq',rfl⟩))
  rw [(exactRead f facts word).2 _ g]
  obtain ⟨low,v⟩ := highOffset (f:=f) facts l
  unfold tint R5TRNeighbors.label
  rw [if_neg l,if_neg low,v]
  exact .more (.more (.high _))
end
end R5TRRestore
