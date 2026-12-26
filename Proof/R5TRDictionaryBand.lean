import R5TRDictionaryLocal
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
namespace R5TRDictionary
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame R5TRReadback
open R5TRAssembly R5TRHigher R5TRHigher.Join R5TRCursor R5TRBooks
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {s : Stage G} {u : Program.State a s} {J : Program a}
  {n : ℕ} {p x y : M.R} {b H i j k : M.N}
variable {c : Codes G} {r t w α : M.R}
open R5TRPropagate (entry)
open scoped Classical in
def height (G : Ground M) : ℕ → M.R → M.N :=
  Nat.rec (motive:=fun _ => M.R → M.N) (fun _ => grade G 0) (fun n prev z =>
    if G.col z G.zero = G.numeral G.zero then prev (G.col z G.one) else grade G (n+1))

omit [LinearOrder M.N] [Zero M.N] in
theorem heightL (G : Ground M) (n : ℕ) (r : M.R) : height G (n+1) (left G r) = height G n r := by
  simp only [height]
  rw [left,(R5TRBooks.sides G _ _).1,if_pos rfl,(R5TRBooks.sides G _ _).2]

omit [LinearOrder M.N] [Zero M.N] in
theorem heightR (G : Ground M) (n : ℕ) (r : M.R) : height G (n+1) (right G r) = grade G (n+1) := by
  simp only [height]
  rw [right,(R5TRBooks.sides G _ _).1,if_neg (fun e => G.ar.succ_ne _ (G.numeral_inj e))]

local notation "pg" => u.r.p

theorem bounded (v : Made a n s u c) (hr : (pg).axis.has r) (x : M.R) :
    (pg).cursor.atCut r x ≤ R5TRCursor.endAt f n x ∧
    (pg).cursor.atCut r x ≤ R5TRTerminal.pos R (col f x) (height G n r) ∧
    height G n r ≤ grade G n := by
  induction v generalizing r with
  | origin =>
    have eq : (Program.State.zero a).r.p.cursor.atCut r x = R5TRCursor.endAt f 0 x := by
      rw [endZero facts]; exact lastPos f _
    exact ⟨eq.le,eq.le,le_rfl⟩
  | @push n s u c v K pay h ih =>
    let d := setup (a:=a) u.paid pay
    let p := ((program a).slice n s (cutsPaid G _ _ a.w u.paid pay)).page a K
    rcases hr with ⟨r,e,rfl⟩|⟨r,e,rfl⟩
    · obtain ⟨b,z,l⟩ := ih e
      have eq := u.r.p.cutL p r x
      change (u.r.p.join p).cursor.atCut (left G r) x ≤ _ ∧
        (u.r.p.join p).cursor.atCut (left G r) x ≤ _ ∧ height G _ (left G r) ≤ _
      erw [eq,heightL G n r]
      exact ⟨b.trans (nextEnd facts n x),z,l.trans (nextGrade f n).le⟩
    have eq := u.r.p.cutR p r x
    change _ = ((program a).cursor n s).atCut r x at eq
    rw [programAt d] at eq
    change (u.r.p.join p).cursor.atCut (right G r) x ≤ _ ∧
      (u.r.p.join p).cursor.atCut (right G r) x ≤ _ ∧ height G _ (right G r) ≤ _
    erw [eq,heightR G n r]
    exact ⟨(d.bounds _ _).2,(d.bounds _ _).2,le_rfl⟩

omit [LinearOrder M.N] [Zero M.N] in
theorem identify {L H : Axis M} (hw : (cuts G L H).has (tick G w true)) :
    (words G (sum G L H)).has w ∧ involves G H w := by
  rcases hw with ⟨_,⟨_,_,rfl,e,_⟩,b⟩|⟨_,_,b⟩
  · obtain ⟨rfl,_⟩ := G.pair_eq (G.pair_eq b).2
    exact e
  exact (Join.apart _ _ b.symm).elim

theorem newEvent {d : Setup a n s} (eq : (glue d c).right w = right G r) :
    r = tick G w true := by
  simp only [glue] at eq
  split at eq
  · exact (G.pair_eq eq).2.symm
  exact (Join.apart _ _ eq).elim

theorem oldEvent {d : Setup a n s} (eq : (glue d c).right w = left G r) :
    c.right (unlift G s.colors w) = r := by
  simp only [glue] at eq
  split at eq
  · exact (Join.apart _ _ eq.symm).elim
  exact (G.pair_eq eq).2

omit [LinearOrder M.N] [Zero M.N] in
theorem priorUnique {A : Axis M} (p : Paid A) (h : Adj A r w) (g : Adj A t w) : r = t := by
  rcases g.2.2.2 _ h.1 h.2.2.1 with e|e
  · exact e
  rcases h.2.2.2 _ g.1 g.2.2.1 with b|b
  · exact b.symm
  exact (p.order.irrefl _ h.1 (p.order.trans _ _ _ h.1 g.1 h.1 e b)).elim

omit [LinearOrder M.N] [Zero M.N] in
theorem priorOld {A B : Axis M} (h : Adj (sum G A B) t (left G r)) :
    ∃ z, t = left G z ∧ Adj A z r := by
  obtain ⟨⟨t,v,rfl⟩|⟨_,_,rfl⟩,e,l,p⟩ := h
  · obtain ⟨_,u,q⟩|⟨_,_,q⟩ := e
    · obtain rfl := (G.pair_eq q).2
      exact ⟨_,rfl,v,u,unlow l,fun _ i b => (p _ (lhs B i) (Join.low B i b)).imp
        (fun g => (G.pair_eq g).2) unlow⟩
    exact (Join.apart _ _ q.symm).elim
  exact (back l).elim

theorem colourOld (v : Made a n s u c) (h : M.upper x (domain a.W a.F f))
    (e : (a.B α).head R x i k H) (l : i < R5TRCursor.endAt f n x) :
    colour a (n+1) x i = liftLetter G (c.colour x i) := by
  obtain ⟨t,b,d,p,q⟩ := R5TRBooks.source f ((domainAt _ _ _ _).mp h).1
  have y : f.At t b i k H := (R5TRTrack.slot_of_column R facts q _).trans e
  have z : (readings path).level H < grade G n := by
    change R5TRRank.level.get G.ar.raw H < _
    rw [R5TRRank.level.agree G.ar.raw R.toRaw]
    exact R5TRTerminal.before_cursor facts l e
  rw [v.colour,colourAt p y,colourAt p y,dyeSucc,if_neg z.ne,liftRight]
end
end R5TRDictionary
