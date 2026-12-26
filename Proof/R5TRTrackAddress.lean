import R5TRTrackPath
set_option autoImplicit false
namespace R5TRTrack
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open Primrec (fst snd const)
open BTBMS (ColAddr)
open R4Validity (enc col cell)
noncomputable section

abbrev Route := List (ℕ × ℕ)
abbrev Addr := Route × ℕ
abbrev Slot := Addr × ℕ

def address (a : Addr) : ColAddr := ⟨a.1,a.2⟩
def tuple (a : ColAddr) : Addr := (a.path,a.col)
def number (a : Addr) := (address a).num 0

theorem pr_number : Primrec number := by
  have h := Primrec.list_foldr (h := fun _ (z : (ℕ × ℕ) × ℕ) => z.1.1 + 1 + z.2)
    (fst (α := Route) (β := ℕ)) (const 0)
    (.mk (Primrec.nat_add.comp (Primrec.succ.comp (fst.comp (fst.comp snd))) (snd.comp snd)))
  refine (Primrec.nat_add.comp h snd).of_eq ?_
  rintro ⟨p,j⟩
  simp only [number,address,ColAddr.num,Nat.zero_add]
  induction p with
  | nil => rfl
  | cons a p ih => simp only [List.foldr_cons,List.map_cons,List.sum_cons]; omega

def lookup (x : Expr) (z : ℕ × ℕ) : Option Entry :=
  x.columns[z.1]?.bind fun c => c.entries[z.2]?

def inside (x : Expr) (p : Route) :=
  p.foldl (fun o z => o.bind fun b => (lookup b z).map Prod.snd) (some x)

def column (x : Expr) (a : Addr) := (inside x a.1).bind fun b => b.columns[a.2]?
def slot (x : Expr) (s : Slot) := (column x s.1).bind fun c => c.entries[s.2]?

theorem pr_lookup : Primrec₂ lookup := .mk (Primrec.option_bind
  (Primrec.list_getElem?.comp (pr_columns.comp fst) (fst.comp snd))
  (.mk (Primrec.list_getElem?.comp (pr_entries.comp snd) (snd.comp (snd.comp fst)))))

theorem pr_inside : Primrec₂ inside := .mk (Primrec.list_foldl
  (h := fun _ z => z.1.bind fun b => (lookup b z.2).map Prod.snd)
  snd (Primrec.option_some.comp fst) (.mk (Primrec.option_bind (fst.comp snd)
    (.mk (Primrec.option_map (pr_lookup.comp snd (snd.comp (snd.comp fst)))
      (.mk (snd.comp snd)))))))

theorem pr_column : Primrec (fun z : Expr × Addr => column z.1 z.2) :=
  Primrec.option_bind (pr_inside.comp fst (fst.comp snd))
    (.mk (Primrec.list_getElem?.comp (pr_columns.comp snd) (snd.comp (snd.comp fst))))

theorem pr_slot : Primrec (fun z : Expr × Slot => slot z.1 z.2) :=
  Primrec.option_bind (pr_column.comp (fst.pair (fst.comp snd)))
    (.mk (Primrec.list_getElem?.comp (pr_entries.comp snd) (snd.comp (snd.comp fst))))

theorem inside_enc (x : BTBMS.Forest) (p : Route) :
    inside (enc x) p = (x.forestAt p).map enc := by
  induction p generalizing x with
  | nil => rfl
  | cons a p ih =>
    simp only [inside,List.foldl_cons,Option.bind_some,lookup,R4Validity.columns,
      List.getElem?_map,BTBMS.Tree.forestAt]
    cases x.cols[a.1]? with
    | none => clear ih; simp; induction p <;> simp_all
    | some c =>
      simp only [Option.map_some,Option.bind_some,R4Validity.entries,List.getElem?_map]
      cases c[a.2]? with
      | none => clear ih; simp; induction p <;> simp_all
      | some b => exact ih b.2

theorem column_enc (x : BTBMS.Forest) (a : Addr) :
    column (enc x) a = (x.colAt (address a)).map col := by
  rw [column,inside_enc,address,BTBMS.Tree.colAt]
  cases x.forestAt a.1 <;> simp [R4Validity.columns]

theorem slot_enc (x : BTBMS.Forest) (s : Slot) :
    slot (enc x) s = (x.entryAt ⟨address s.1,s.2⟩).map cell := by
  rw [slot,column_enc,BTBMS.Tree.entryAt]
  cases x.colAt (address s.1) <;> simp [R4Validity.entries]

abbrev Search := (ℕ × Route) × Route × ℕ × ℕ

def seek (z : Search) :=
  (ColAddr.resolveAux z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2).map tuple

def next (z : Search) : Search :=
  let b := z.2.1.head?.getD (0,0)
  ((z.1.1+b.1+1,z.1.2 ++ [b]),z.2.1.tail,z.2.2)

def findStep (z : Search) (o : Option Addr) :=
  let k := z.1.1
  let q := z.2.2.2
  let hit := some (z.1.2,q-k)
  if z.2.1 = [] then if k ≤ q ∧ q < k + z.2.2.1 then hit else none
  else if k ≤ q ∧ q ≤ k + (z.2.1.head?.getD (0,0)).1 then hit else o

theorem pr_next : Primrec next := by
  have z := @Primrec.id Search _
  have b := Primrec.option_getD.comp (Primrec.list_head?.comp (fst.comp (snd.comp z)))
    (const (0,0))
  exact ((Primrec.succ.comp (Primrec.nat_add.comp (fst.comp fst) (fst.comp b))).pair
    (Primrec.list_append.comp (snd.comp fst) (Primrec.list_cons.comp b (const [])))).pair
      ((Primrec.list_tail.comp (fst.comp snd)).pair (snd.comp snd))

theorem pr_findStep : Primrec₂ findStep := by
  have z := @fst Search (Option Addr) _ _
  have k := fst.comp (fst.comp z)
  have q := snd.comp (snd.comp (snd.comp z))
  have l := fst.comp (snd.comp z)
  have b := Primrec.option_getD.comp (Primrec.list_head?.comp l) (const (0,0))
  have hit := Primrec.option_some.comp ((snd.comp (fst.comp z)).pair (Primrec.nat_sub.comp q k))
  have lo := Primrec.nat_le.comp k q
  exact .mk (Primrec.ite (Primrec.eq.comp l (const []))
    (Primrec.ite (lo.and (Primrec.nat_lt.comp q (Primrec.nat_add.comp k
      (fst.comp (snd.comp (snd.comp z)))))) hit (const none))
    (Primrec.ite (lo.and (Primrec.nat_le.comp q (Primrec.nat_add.comp k (fst.comp b)))) hit snd))

theorem pr_seek : Primrec seek := by
  apply pr_chain _ (fun z => z.2.1.length) next findStep
    (Primrec.list_length.comp (fst.comp snd)) pr_next pr_findStep
  rintro ⟨⟨k,p⟩,_|⟨⟨c,i⟩,l⟩,j,q⟩ o h
  · simp only [seek,findStep,ColAddr.resolveAux,if_true]; split <;> rfl
  · rw [h (Nat.lt_succ_self _)]
    simp only [seek,findStep,ColAddr.resolveAux,List.cons_ne_nil,if_false,List.head?_cons,
      Option.getD_some]; by_cases t : k ≤ q ∧ q ≤ k + c <;> simp [t,next,tuple]

def resolve (a : Addr) (q : ℕ) := ((address a).resolve 0 q).map tuple

theorem pr_resolve : Primrec (fun z : Addr × ℕ => resolve z.1 z.2) :=
  pr_seek.comp ((const (0,[])).pair ((fst.comp fst).pair ((snd.comp fst).pair snd)))

theorem true_parent {x : BTBMS.Forest} (v : BTBMS.Scan.CondV x) (s : Slot)
    {k : ℕ} {h : Expr} (e : slot (enc x) s = some (k,h)) :
    ∃ q a c, k = q+1 ∧ resolve s.1 q = some a ∧ number a = q ∧ number a < number s.1 ∧
      column (enc x) a = some c := by
  rw [slot_enc, Option.map_eq_some_iff] at e
  obtain ⟨⟨q,b⟩,he,hq⟩ := e
  obtain ⟨o,ho⟩ := Option.isSome_iff_exists.mp (v _
    ((BTBMS.Tree.mem_entryAddrs_iff _ _).mpr (by rw [he]; rfl)) q b he)
  obtain ⟨_,hc,_⟩ := BTBMS.Tree.colAt_of_entryAt he
  obtain ⟨hs,hn⟩ := (ColAddr.resolve_spec _ _ _ _).mp ho
  obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp (BTBMS.Closure.onStack_colAt (E := x)
    (by rw [hc]; rfl) hs)
  refine ⟨q,tuple o,col d,(congrArg Prod.fst hq).symm,?_,hn,?_,?_⟩
  · exact congrArg (Option.map tuple) ho
  · change o.num 0 < _; rw [hn]; exact ColAddr.resolve_lt ho
  · rw [column_enc]; exact congrArg (Option.map col) hd
end
end R5TRTrack
