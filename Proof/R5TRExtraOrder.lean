import R5TRExtraOrderChart
import R5TRExtraOrderCompare
import R5TRExtraLog
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
namespace R5TRExtraOrder
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRAssembly
open R5TRSibling (AtName Chain dictionary readName)
open R5WCode
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {F F' : M.F} {W : Window G} {q tok p b d t y x : M.R} {i j k : M.N}
open R5TRLastWord (Reads named trunk)
open R5TRSplit (owner raw)
open R5TRAssembly.Request (allSlots)
variable (facts : Facts M) (c : Chart G (axis W) (R5TRExtraLog.Update f) F)
  (o : Chart G (axis W) (Update f) F') {n : ℕ} {s a u H : M.N}
local notation "D" => dictionary W f facts
local notation "T₀" => T f (frozen W f facts) (axisPaid W) F' n
local notation "T₁" => T f D (axisPaid W) F n
local notation "Q" => allSlots G q
local notation "σ" => stamp G (G.pair Q tok)

include c o in
theorem ordinary (h : (T₀).Request q) :
    (T₁).Request q ∧ ∃ tok, G.edge (tokens W F') q tok ∧ G.edge (tokens W F) q tok ∧
      ∀ y, G.edge F (stamp G (G.pair q tok)) y ↔ G.edge F' (stamp G (G.pair q tok)) y := by
  obtain ⟨tok,t,_⟩ := R5TRFibres.grant W F' h.1.1
  refine ⟨⟨⟨?_,?_⟩,h.2⟩,tok,t,keepToken c o t,ordinaryRow c o ⟨h.1.1,h.2⟩ t⟩
  · intro i
    obtain ⟨p,j,x,v,e⟩ := h.1.1 i
    obtain ⟨w,s,a,d,k,H,r,b,y,g⟩ := (R5TRFibres.read ..).mp v
    refine ⟨p,j,x,(R5TRFibres.read ..).mpr ⟨keepWritten c o w,s,a,d,k,H,r,b,y,?_⟩,e⟩
    obtain ⟨_,m,u⟩ := w
    unfold Frozen.Whole Frozen.letter
    rw [R5TRSibling.readOld facts W (chartRegistered o m u)]
    exact g
  intro i
  exact ((D).compare ..).mpr (((frozen W f facts).compare ..).mp (h.1.2 i))

include c in
theorem beforeTerminal (t : G.edge (tokens W F) Q tok) (eq : G.col (G.col q i) G.zero = mother G s a p)
    (src : program pr_column R (R.pair (f.p.stateAt s) a) = R.S j)
    (word : (D).Whole R (mother G s a p) a (trunk R (f.p.stateAt s) a) x)
    (r : raw R (trunk R (f.p.stateAt s) a) u = R.S (R.S k)) (low : k < owner R a) :
    ∃ b, AtName f (mother G s a p) k b ∧ G.col x u = named G b ∧ (axis W).lt b σ := by
  obtain ⟨b,⟨m,v⟩,_⟩ := ((tokenAt _ _ _ _).mp t).1 (G.pack i G.zero)
  rw [Request.motherAt,Ground.pack,G.ar.raw.left_pair,eq] at v
  have w : Written G (axis W) F (mother G s a p) := ⟨b,m,v⟩
  obtain ⟨z,h,g⟩ := (actual c).namesAt facts w ((actual c).body facts w src (.inl rfl)) word r low
  exact ⟨z,h,g,(actual c).terminal t eq h⟩

include c in
theorem terminalRead (t : G.edge (tokens W F) Q tok) (eq : G.col (G.col q i) G.zero = mother G s a p)
    (link : Link R (f.p.stateAt s) u a) :
    ∃ d j, let x := name G s u j d
           G.edge F σ (mother G s u d) ∧ M.upper x (domain W F f) ∧
           ∃ z, Reads f D (R5TRSibling.firstKey f x) z ∧ G.col z (R.S R.zero) = named G σ := by
  obtain ⟨d,w,_⟩ := R5TRExtraLog.issue facts c t eq link
  obtain ⟨l,_,src,_⟩ := (step_iff f facts _ _ _).mpr link
  let x := name G s u (limit R l) d
  have z : Static f x := ⟨_,_,_,_,rfl,src⟩
  have v : Past W F (G.col x G.zero) σ := ⟨stamped W _,by unfold x; rw [aliasMother]; exact w⟩
  have h := (domainAt W F f x).mpr ⟨z,_,v.1,v.2⟩
  obtain ⟨_,_,e,b⟩ := (actual c).first facts z v
  obtain ⟨y,r⟩ := R5TRLastWord.readExists D h (program pr_skip R (col f x))
  exact ⟨d,_,w,h,y,r,(actual c).namedAt facts h r e b⟩

include c in
theorem beforeOrdinary {j' : M.N} (t : G.edge (tokens W F) q tok) (eq : Rows.mother G (G.col q i) = mother G s a p)
    (src : f.At s a j u H) (word : (D).Whole R (mother G s a p) a H x)
    (r : raw R H j' = R.S (R.S k)) (low : k < owner R a) :
    ∃ b, AtName f (mother G s a p) k b ∧ G.col x j' = named G b ∧ (axis W).lt b (stamp G (G.pair q tok)) := by
  obtain ⟨b,⟨m,v⟩,_⟩ := ((tokenAt _ _ _ _).mp t).1 i
  rw [eq] at v
  have w : Written G (axis W) F (mother G s a p) := ⟨b,m,v⟩
  obtain ⟨z,h,g⟩ := (actual c).namesAt facts w ((actual c).height facts w src) word r low
  exact ⟨z,h,g,(actual c).request t eq h⟩
end
end R5TRExtraOrder
