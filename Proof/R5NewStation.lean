import R5NewStationTable
import R5TriUpper

/-! §6 在原版 0302 的所有站位解释 §5 的站位公理。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
noncomputable section
namespace R5NewStation
open GapStudy GapStudy.Refutation GapStudy.Station GapStudy.ThreeSort
open GapStudy.ThreeSort.Arithmetic.Primitive IBLP IBLP.Shift
open R5TriUpper (sc atlas store book ext)
open R5IblpStations (local_rules G Q)

variable (q : Presented)
abbrev ops := local_rules.realize.moves q
abbrev system := (store q).system (ops q)
abbrev decl := Storage.declarations (ops q) local_rules.realize.allocate

abbrev actual : Table where
  S := sc.G
  N := ℕ
  zero := 0
  succ := Nat.succ
  rel := OneY.PairPTO.ACA.standard
  χ := q.relation
  P b w := b ≤ w.n
  R := (book q).R
  F := (book q).F
  A := (book q).args
  T := (system q).K.M
  read := id
  number := Vec.number
  real := Vec.real
  fam := Vec.fam
  m := fun {w} => (book q).lower.has (w:=w)
  u := fun {w} => (book q).upper.has (w:=w)
  E := (ext q).E
  O d _ t a := (system q).K.ok d (t,a)
  V p _ t a := (system q).K.pos p (t,a)
  AN p _ x a := (decl q).nAuth 0 (.base p) (x,a)
  AR k p _ y a := (decl q).rAuth k (.base p) (y,a)

variable {w : Position 0}

theorem block_iff (k : ℕ) (p : Low) (a : (book q).Args w) :
    (actual q).block k p a ↔ (system q).challenge k (.base p) a := by
  induction k generalizing a with
  | zero =>
    obtain ⟨y⟩ := (book q).fam w
    exact ⟨fun h => ⟨fun _ => y,h⟩,fun ⟨_,h⟩ => h⟩
  | succ k ih =>
    constructor
    · rintro ⟨y,e⟩
      obtain ⟨z,b⟩ := (ih _).mp e
      exact ⟨cons z y,b⟩
    rintro ⟨z,b⟩
    exact ⟨z 0,(ih _).mpr ⟨z ∘ Nat.succ,b⟩⟩

theorem trial (k : ℕ) (p : Low) (a : (book q).Args w) :
    (actual q).block k p a ↔ atlas.rights.trial ((store q).pos w) k (.base p) a :=
  (block_iff q k p a).trans ((ops q).trial_eq k (.base p) a)

theorem inputs (p : Gate) (t : (system q).K.M.D w) (a : (book q).Args w) :
    (actual q).challenge p t a ↔ atlas.rights.attack ((store q).pos w) (.gate p t a) := by
  refine Iff.trans ?_ ((ops q).inputs_eq p t a)
  cases p with
  | bar k _ => cases k <;> exact Iff.rfl
  | _ => exact Iff.rfl

theorem chooseSide (r : atlas.stock.Request w) (e : atlas.rights.allowed 0 r)
    (b : ℕ) (h : cost b ≤ w.n) :
    ∃ v, ∃ f : sc.G.Hom w v, b ≤ sc.pay v ∧
      ((store q).pos v (r.public.map f) ∨ atlas.rights.attack ((store q).pos v) (r.map f)) := by
  by_cases a : ∃ v, ∃ f : sc.G.Hom w v, b ≤ sc.pay v ∧
      atlas.rights.attack ((store q).pos v) (r.map f)
  · obtain ⟨v,f,c,z⟩ := a
    exact ⟨v,f,c,.inr z⟩
  obtain ⟨v,f,c,z⟩ := R5TriUpper.record q b r e h (fun _ f l t => a ⟨_,f,l,t⟩)
  exact ⟨v,f,c,.inl z⟩

theorem gate (p : Gate) (t : (system q).K.M.D w) (a : (book q).Args w)
    (l : 0 < p.depth) (h : (actual q).O p.depth t a) :
    (actual q).Duel (actual q).T (@(actual q).V p) (fun {_} => (actual q).challenge p) t a := by
  have e {v} (s : (system q).K.M.D v) (u : (book q).Args v) :
      (actual q).V p s u ↔ (store q).pos v (.gate p s u) := by
    cases p <;> first | exact Iff.rfl | cases l
  constructor
  · intro y z
    exact (ops q).open_record (.gate p t a) ⟨l,h⟩ ((e t a).mp y) ((inputs q p t a).mp z)
  intro b c
  obtain ⟨v,f,d,z⟩ := chooseSide q (.gate p t a) ⟨l,h⟩ b c
  exact ⟨v,f,d,z.imp (e _ _).mpr (inputs q p _ _).mpr⟩

theorem rules : (actual q).Rules where
  worlds := ⟨R5IblpStations.seat 0⟩
  names v := by
    obtain ⟨x⟩ := (book q).real v
    obtain ⟨y⟩ := (book q).fam v
    exact ⟨⟨x⟩,⟨y⟩,⟨⟨fun _ => 0,fun _ => x,fun _ => y⟩⟩,⟨fun _ => none⟩⟩
  bottom _ := Nat.zero_le _
  drop l h := Nat.le_trans l h
  readN _ _ := rfl
  readR _ _ := rfl
  readF _ _ := rfl
  readMap _ _ := rfl
  mapN _ _ _ := rfl
  mapR f a x := Circuit.moveR x f a
  mapF f a y := by
    change (book q).move f (Vec.fam a y) = ((book q).move f a).fam _
    simp [Ledger.move,Vec.map,Vec.fam]
  keepM f := (book q).lower.keep f
  keepU f := (book q).upper.keep f
  eq _ _ _ _ := Iff.rfl
  rel _ _ _ _ _ := Iff.rfl
  mem _ _ _ _ := Iff.rfl
  elem _ _ _ _ := Iff.rfl
  mark h l := local_rules.realize.allocate.mark h l
  newN h := local_rules.realize.allocate.newN h
  newR h := local_rules.realize.allocate.newR h
  keepO f _ _ _ h := local_rules.realize.allocate.keep f h
  keepV f p t a h := (ops q).gate_keep p f (x:=(t,a)) h
  prepare d b v a c := R5TriUpper.mask d b v c a
  gate p _ t a l h := gate q p t a l h
  makeN p b _ a c := R5TriUpper.makeN 0 (.base p) b a c
  makeR k p b _ a c := R5TriUpper.makeR k (.base p) b a c
  duelN p _ x a h := by
    constructor
    · exact fun y z => (ops q).open_record (.nums 0 (.base p) x a) ⟨le_rfl,h⟩ y ((trial q _ _ _).mp z)
    intro b c
    obtain ⟨v,f,d,z⟩ := chooseSide q (.nums 0 (.base p) x a) ⟨le_rfl,h⟩ b c
    exact ⟨v,f,d,z.imp id (trial q _ _ _).mpr⟩
  duelR k p _ y a h := by
    constructor
    · exact fun x z => (ops q).open_record (.sets k (.base p) y a) ⟨le_rfl,h⟩ x ((trial q _ _ _).mp z)
    intro b c
    obtain ⟨v,f,d,z⟩ := chooseSide q (.sets k (.base p) y a) ⟨le_rfl,h⟩ b c
    exact ⟨v,f,d,z.imp id (trial q _ _ _).mpr⟩
  through b _ x h e j := R5TriUpper.through q b x h e j
  pass f := (ext q).pass f
  back b v n c h := R5TriUpper.back q b v c n h

theorem start (i : ℕ) : (actual q).start i ↔ R5TriUpper.start q i := Iff.rfl

theorem start_iff (i : ℕ) : (actual q).start i ↔ R (G i) + 1 < q.otp :=
  R5TriUpper.start_iff q i

theorem initial (d : ℕ) :
    ((actual q).Rules ∧ ∀ i ≤ d, (actual q).start i) ↔ R (G d) + 1 < q.otp := by
  rw [← start_iff]
  exact ⟨fun h => h.2 d le_rfl,fun e => ⟨rules q,fun _ l => (rules q).start_mono l e⟩⟩
end R5NewStation
