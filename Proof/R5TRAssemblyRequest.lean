import R5TRAssemblyPlan
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
namespace R5TRAssembly
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRHigher R5TRBooks
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {W : Window G} {F H L S : M.F} {P : Axis M} {facts : Facts M} {n : ℕ} {q tok : M.R}
namespace Request
section
variable (G : Ground M) (q : M.R)

def atSlot (i j : M.N) := G.pair (G.numeral G.zero) (G.pair (G.col (G.col q i) G.zero) (G.numeral j))

def Lists (u : M.R) := ∀ i j, G.col u (G.pack i j) = atSlot G q i j

section
omit [LinearOrder M.N] [Zero M.N]
theorem slotLow {X : Type} {Γ : Ctx M X} {q : X → M.R} {i j : X → M.N}
    (v : Real Γ q) (w : Local.Num Γ i) (t : Local.Num Γ j) :
    Real Γ (fun z => atSlot G (q z) (i z) (j z)) :=
  (Real.const _).pair G ((G.col_def (G.col_def v w) (Local.Num.const _)).pair G (t.numeral G))

theorem list (q : M.R) : ∃! u, Lists G q u := by
  obtain ⟨u,e⟩ := G.of_bits (P:=fun k t => ∃ i j, G.pack i j = k ∧ M.lower t (atSlot G q i j)) (by
    intro _ _ _ _ k t
    refine exN ?_
    intro _ _ _ r _ i
    refine exN ?_
    intro _ _ _ z _ j
    have p := r.trans z
    have b := num (z.num i)
    exact ((b.pair G (num j)).eq (num (p.num k))).and
      ((num (p.num t)).mem (slotLow G (Real.const _) b (num j))))
  have l : Lists G q u := by
    intro i j
    refine M.real_ext fun t => (e _ _).trans ⟨?_,fun h => ⟨_,_,rfl,h⟩⟩
    rintro ⟨v,w,k,h⟩
    obtain ⟨rfl,rfl⟩ := OmegaY.PTO.Gap.SetTree.pair_inj G.ar k
    exact h
  refine ⟨u,l,fun v h => ?_⟩
  by_contra ne
  obtain ⟨k,_,n⟩ := Words.first G ne
  apply n
  rw [←G.ar.raw.pair_unpair k]
  exact (h _ _).trans (l _ _).symm

def allSlots := (list G q).choose

theorem atPair (i j : M.N) : G.col (allSlots G q) (G.pack i j) = atSlot G q i j :=
  (list G q).choose_spec.1 i j

theorem low {X : Type} {Γ : Ctx M X} {q : X → M.R} (v : Real Γ q) :
    Real Γ (fun z => allSlots G (q z)) := by
  constructor
  intro _ Δ π r y h
  have l : Simple Δ (fun z => Lists G (q (π z)) (y z)) := by
    refine allN ?_
    intro _ _ _ t _ i
    refine allN ?_
    intro _ _ _ k _ j
    have n := num (k.num i)
    exact (G.col_def (real ((t.trans k).real h)) (n.pair G (num j))).eq
      (slotLow G (v.comp (r.trans (t.trans k))) n (num j))
  exact l.congr fun _ => ⟨fun e => (list G _).unique (list G _).choose_spec.1 e,
    fun e => e ▸ (list G _).choose_spec.1⟩

theorem motherAt (k : M.N) : Rows.mother G (G.col (allSlots G q) k) =
    G.col (G.col q (G.ar.raw.left k)) G.zero := by
  conv_lhs => rw [←G.ar.raw.pair_unpair k,show G.ar.raw.pair = G.pack from rfl,atPair]
  unfold Rows.mother atSlot
  rw [(R5TRBooks.sides G _ _).2,(R5TRBooks.sides G _ _).1]

theorem grant (W : Window G) (F : M.F) {t : M.R}
    (s : ∀ i, Written G (axis W) F (Rows.mother G (G.col t i))) :
    ∃! tok, G.edge (tokens W F) t tok := by
  obtain ⟨b,u⟩ := late W F t s
  obtain ⟨H,v⟩ := unary_family G.low (P:=Late W F t)
    (fun x => lateLow W F (Real.const _) (real x))
  obtain ⟨d,_,w,l⟩ := W.well.wf H ⟨b,rfl,(v b).mpr u⟩
  have e := (tokenAt W F t d).mpr ⟨(v _).mp w,fun y k j => l y rfl j ((v _).mpr k)⟩
  exact ⟨d,e,fun _ h => uniqueToken W F h e⟩
end

end
variable (a : Start f facts)

def pool : Pools G :=
  let B := bottom a.W a.F f a.bottomCmp
  ⟨graph G (E:=fun q => G.edge B.carrier (allSlots G q))
    (fun q t => (low G (real q)).edge G (real t) (Term.const _)),B.relation⟩

theorem poolAt (q : M.R) : (pool a).row q = (bottom a.W a.F f a.bottomCmp).row (allSlots G q) := by
  let B := bottom a.W a.F f a.bottomCmp
  apply axisEq
  · exact fun t => graphAt G (E:=fun q => G.edge B.carrier (allSlots G q))
      (fun q t => (low G (real q)).edge G (real t) (Term.const _)) q t
  intro x y
  exact (relationAt f a.cmp _ q x y).trans (relationAt f a.cmp _ _ x y).symm

def kept := graph G (E:=fun q α => ∃ tok, α = stamp G (G.pair (allSlots G q) tok) ∧
  G.edge (tokens a.W a.F) (allSlots G q) tok) (fun q α => exR fun _ k _ t =>
    let u := low G (real (k.real q))
    ((real (k.real α)).eq ((Real.const _).pair G (u.pair G (real t)))).and (u.edge G (real t) (Term.const _)))

theorem keptAt (q α : M.R) : G.edge (kept a) q α ↔ ∃ tok, α = stamp G (G.pair (allSlots G q) tok) ∧
    G.edge (tokens a.W a.F) (allSlots G q) tok :=
  graphAt G (E:=fun q α => ∃ tok, α = stamp G (G.pair (allSlots G q) tok) ∧
  G.edge (tokens a.W a.F) (allSlots G q) tok) (fun q α => exR fun _ k _ t =>
    let u := low G (real (k.real q))
    ((real (k.real α)).eq ((Real.const _).pair G (u.pair G (real t)))).and (u.edge G (real t) (Term.const _))) q α

variable {s b u : M.N} {d : M.R}

theorem sent : Sent f s b u d (G.pair (allSlots G q) tok) ↔
    (∃ i, G.col (G.col q i) G.zero = mother G s b d) ∧
    ∃ j k H, f.At s b j k H ∧ R5TRTrack.InHeight R (R.pair b j) u := by
  constructor
  · rintro ⟨_,_,l,j,_,k,H,e,y,v,h⟩
    obtain ⟨rfl,rfl⟩ := G.pair_eq e
    refine ⟨⟨G.ar.raw.left l,?_⟩,j,k,H,v,h⟩
    rw [←motherAt,y,Rows.mother,(R5TRBooks.sides G _ _).2,aliasMother]
  rintro ⟨⟨i,z⟩,j,k,H,v,h⟩
  exact ⟨_,_,G.pack i j,j,G.numeral G.zero,k,H,rfl,by rw [atPair,atSlot,z]; rfl,v,h⟩

theorem issue (v : G.edge (tokens a.W a.F) (allSlots G q) tok)
    (h : Sent f s b u d (G.pair (allSlots G q) tok)) (link : R5TRTrack.Link R (f.p.stateAt s) u b) :
    ∃ e j, ((pool a).row q).has (name G s u j e) ∧
      G.edge a.F (stamp G (G.pair (allSlots G q) tok)) (mother G s u e) ∧
      Grow f (stamp G (G.pair (allSlots G q) tok)) (mother G s b d) (mother G s u e) := by
  obtain ⟨⟨i,eq⟩,_⟩ := sent.mp h
  obtain ⟨β,⟨hb,w⟩,lt⟩ := ((tokenAt _ _ _ _).mp v).1 (G.pack i G.zero)
  rw [motherAt,Ground.pack,G.ar.raw.left_pair,eq] at w
  obtain ⟨_,l,D,A,z,e⟩ := chartRegistered a.writes hb w
  obtain ⟨rfl,rfl,rfl⟩ := motherInj e
  have k := (step_iff f facts _ _ _).mpr link
  obtain ⟨c,_,g,_⟩ := k
  have step := (step_iff f facts _ _ _).mpr link
  obtain ⟨V,B,_,e,p,t,w'⟩ := addChild facts a.writes (stamped a.W _) z step
    (.inr ⟨_,rfl,h⟩) (.inr ⟨β,w,hb,lt⟩)
  refine ⟨_,limit R c,?_,w',s,l,D,A,V,B,rfl,by rw [e],p,t,by rwa [e],?_⟩
  · rw [poolAt,actualBottom facts a.writes _ v,aliasMother]
    exact ⟨⟨_,_,_,_,rfl,g⟩,w'⟩
  rw [e]; exact .inr ⟨_,rfl,h⟩
end Request
end
end R5TRAssembly
