import R5TRSibling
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

/-- Only a single backward step is needed. No test on the content of a request. -/
def Back (W : Window G) (F : M.F) (f : Frame path R) := ∀ t y, (axis W).has t → G.edge F t y →
  ∃ s n U A D B, y = mother G s (R.M.atIndex U (R.M.S n)) (data G (R.M.S n) U A) ∧
    Chain f s (R.M.S n) U ∧ Prefix R G n U D A B ∧ G.col A n = t ∧
    (n = 0 ∨ ∃ b, Past W F (mother G s (R.M.atIndex D n) (data G n D B)) b ∧ (axis W).lt b t)

theorem original (c : Chart G (axis W) (Update f) F) : Back W F f := by
  intro t y ht e
  obtain ⟨_,_,⟨s,n,D,B,U,A,rfl,rfl,pre,last,_⟩,prev⟩ := (chartAt c ht).mp e
  refine ⟨s,n,U,A,D,B,rfl,R5TRSibling.chain (unpack f ((table_iff f _).mpr
    (chartRegistered c ht e))),pre,last,?_⟩
  rcases prev with ⟨⟨_,_,_,_,u⟩,_⟩|⟨b,h,hb,lt⟩
  · exact .inl ((dataInj (motherInj u).2.2).1.trans (f.p.zero.trans R.z))
  exact .inr ⟨b,⟨hb,h⟩,lt⟩

namespace Back
variable (c : Back W F f)
include c

theorem sorted : ∀ t, (axis W).has t → Sorted W F R t := by
  have a := axisPaid W
  refine a.wf.simple G.low (sortedLow W F f (realId M)) ?_
  intro t ht ih s L U A h i li
  obtain ⟨_,n,_,_,D,B,e,_,p,g,old⟩ := c _ _ ht h
  obtain ⟨rfl,_,v⟩ := motherInj e
  obtain ⟨rfl,rfl,rfl⟩ := dataInj v
  have prev (j) (l : j < n) : (axis W).has (G.col A j) ∧ (axis W).lt (G.col A j) t ∧
      ∀ k, k < j → (axis W).lt (G.col A k) (G.col A j) := by
    rcases old with rfl|⟨b,⟨hb,y⟩,lt⟩
    · exact ((R.M.zero _).not_gt l).elim
    obtain ⟨m',r,w⟩ := ih b hb lt _ _ _ _ y j l
    rw [←p.2 j l]
    refine ⟨m',r.elim (fun e' => e'.symm ▸ lt) (fun o => a.order.trans _ _ _ m' hb ht o lt),?_⟩
    intro k lk
    rw [←p.2 k (lk.trans l)]
    exact w k lk
  rcases R.M.cleave li with l|rfl
  · exact ⟨(prev i l).1,.inr (prev i l).2.1,(prev i l).2.2⟩
  rw [g]; exact ⟨ht,.inl rfl,fun j l => (prev j l).2.1⟩

theorem sameTag (c' : Back W F' f) (u : Past W F p b) (v : Past W F' p d) : b = d := by
  obtain ⟨_,n,_,_,_,_,rfl,_,_,h,_⟩ := c _ _ u.1 u.2
  obtain ⟨_,_,_,_,_,_,e,_,_,g,_⟩ := c' _ _ v.1 v.2
  obtain ⟨a,_,rfl⟩ := dataInj (motherInj e).2.2
  rw [←R.s] at a
  obtain rfl := R.succ_injective a
  exact h.symm.trans g

theorem lateOf (c' : Back W F' f)
    (sel : ∀ i, Written G (axis W) F' (Rows.mother G (G.col q i)))
    (h : Late W F q tok) : Late W F' q tok := by
  intro i
  obtain ⟨b,u,lt⟩ := h i
  obtain ⟨d,hd,g⟩ := sel i
  exact ⟨d,⟨hd,g⟩,c.sameTag c' u ⟨hd,g⟩ ▸ lt⟩

/-- Comparing two actual charts only on a common request. -/
theorem tokenIff (c' : Back W F' f)
    (sel : ∀ i, Written G (axis W) F (Rows.mother G (G.col q i)))
    (sel' : ∀ i, Written G (axis W) F' (Rows.mother G (G.col q i))) :
    G.edge (tokens W F) q tok ↔ G.edge (tokens W F') q tok := by
  rw [tokenAt,tokenAt]
  have eq (t) : Late W F q t ↔ Late W F' q t := ⟨c.lateOf c' sel',c'.lateOf c sel⟩
  simp only [Token,eq]

theorem bound (v : Past W F p t) (r : AtName f p k b) :
    (axis W).has b ∧ (b = t ∨ (axis W).lt b t) := by
  obtain ⟨s,L,U,A,i,rfl,_,l,_,rfl⟩ := r
  exact ⟨(c.sorted _ v.1 _ _ _ _ v.2 i l).1,(c.sorted _ v.1 _ _ _ _ v.2 i l).2.1⟩

theorem ordered (facts : Facts M) (w : Written G (axis W) F p)
    (r : AtName f p k b) (v : AtName f p j d) (l : j < k) : (axis W).lt d b := by
  obtain ⟨s,L,U,A,i,rfl,log,h,rfl,rfl⟩ := r
  obtain ⟨_,_,_,_,u,e,_,z,rfl,rfl⟩ := v
  obtain ⟨rfl,_,a⟩ := motherInj e
  obtain ⟨rfl,rfl,rfl⟩ := dataInj a
  obtain ⟨t,ht,y⟩ := w
  apply (c.sorted t ht _ _ _ _ y i h).2.2
  rw [R.s] at l
  have q := (R.M.next _ _).mp (R.M.lt_next_iff.mp l)
  rcases lt_trichotomy u i with m|rfl|m
  · exact m
  · exact (lt_irrefl _ q).elim
  exact (q.not_ge ((log.record facts).increasing facts _ _ m z.le).le).elim

theorem query (facts : Facts M) (w : Written G (axis W) F p) (r : AtName f p k b) :
    G.col ((dictionary W f facts).data p) k = b := by
  obtain ⟨_,m,e⟩ := w
  exact readName facts r (c.bound ⟨m,e⟩ r).1

theorem earlier (u : Past W F p t) (lt : (axis W).lt t (stamp G d)) (r : AtName f p k b) :
    (axis W).lt b (stamp G d) := by
  obtain ⟨hb,l⟩ := c.bound u r
  exact l.elim (fun e => e.symm ▸ lt) (fun v => (axisPaid W).order.trans _ _ _ hb u.1 (stamped W _) v lt)

theorem request (e : G.edge (tokens W F) q tok) (eq : Rows.mother G (G.col q i) = p)
    (r : AtName f p k b) : (axis W).lt b (stamp G (G.pair q tok)) := by
  obtain ⟨t,v,l⟩ := ((tokenAt W F _ _).mp e).1 i
  rw [eq] at v
  exact c.earlier v l r

theorem terminal (e : G.edge (tokens W F) (Request.allSlots G q) tok)
    (eq : G.col (G.col q i) G.zero = p) (r : AtName f p k b) :
    (axis W).lt b (stamp G (G.pair (Request.allSlots G q) tok)) := by
  exact c.request (i:=G.pack i G.zero) e (by rw [Request.motherAt,Ground.pack,G.ar.raw.left_pair,eq]) r
end Back

omit [LinearOrder M.N] [Zero M.N] in
theorem grant (sel : ∀ i, Written G (axis W) F (G.col (G.col q i) G.zero)) :
    ∃! tok, G.edge (tokens W F) (Request.allSlots G q) tok := by
  apply Request.grant
  intro i
  rw [Request.motherAt]
  exact sel _

/-- A missing entry can supply a free default, never a range stamp. -/
theorem queried (facts : Facts M) :
    G.col ((dictionary W f facts).data p) k = stamp G b ↔ AtName f p k (stamp G b) := by
  refine ⟨fun e => ?_,fun v => readName facts v (stamped W _)⟩
  have z := R5TRSibling.readAll W f facts p k
  rw [e] at z
  rcases z with h|⟨_,h⟩
  · exact h.1
  exact (G.ar.succ_ne _ (G.numeral_inj (G.pair_eq h).1)).elim
end
end R5TRExtraOrder
