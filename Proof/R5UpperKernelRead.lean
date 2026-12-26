import R5WCodeBase
import R5AdmissibleDomainWords

/-! Read the original compact word from right to left. An even key stores
columns and an odd key stores the remaining entries of one column. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5UpperKernel
open BTBMS.Scan TBMS.Native R4Validity R5WCode R5AdmissibleDomain.Words
open Primrec (fst snd const)

abbrev Atom := ℕ × ℕ × ℕ
abbrev Tape := List Atom

def letters (l : List WordAtom) : Tape :=
  l.map fun a => ((ofLex a).1,(ofLex (ofLex a).2).1,(ofLex (ofLex a).2).2)

def groups : W → Tape
  | i :: j :: p :: l => (i,j,p) :: groups l
  | _ => []

theorem groups_flat (l : List WordAtom) : groups (flat l) = letters l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨i,j,p⟩ := a
    change (i,j,p) :: groups (flat l) = (i,j,p) :: letters l
    rw [ih]

theorem pr_groups : Primrec groups := by
  let read := fun (l : W) (i : ℕ) => l.getD i 0
  let next := fun l : W => l.drop 3
  refine pr_chain _ List.length next
    (fun l t => if l.length < 3 then [] else (read l 0, read l 1, read l 2) :: t)
    Primrec.list_length (Primrec.list_drop.comp (const 3) Primrec.id) ?_ ?_
  · have r (i : ℕ) := (Primrec.list_getD 0).comp (@fst W Tape _ _) (const i)
    exact .mk (Primrec.ite (Primrec.nat_lt.comp (Primrec.list_length.comp fst) (const 3))
      (const []) (Primrec.list_cons.comp ((r 0).pair ((r 1).pair (r 2))) snd))
  · rintro (_ | ⟨i,_ | ⟨j,_ | ⟨p,l⟩⟩⟩) t h
    · rfl
    · rfl
    · rfl
    · rw [h (by simp [next]; omega)]
      simp [next,read,groups]

abbrev Payload := List Column × List Entry
abbrev Stack := List (ℕ × Payload)

def pop (i : ℕ) (s : Stack) : Payload × Stack :=
  let t := s.head?.getD default
  if t.1 = i then (t.2,s.tail) else (([],[]),s)

theorem pr_pop : Primrec₂ pop := by
  have t := Primrec.option_getD.comp (Primrec.list_head?.comp (@snd ℕ Stack _ _)) (const default)
  exact .mk (Primrec.ite (Primrec.eq.comp (fst.comp t) fst)
    ((snd.comp t).pair (Primrec.list_tail.comp snd)) ((const ([],[])).pair snd))

def prepend (i : ℕ) (c : Column) (s : Stack) : Stack :=
  let r := pop i s
  (i,c :: r.1.1,[]) :: r.2

def push (a : Atom) (s : Stack) : Stack :=
  let i := a.1
  let v := a.2.2 + 1
  if i % 2 = 1 then
    let h := pop (i+1) s
    let t := pop i h.2
    (i,[],(v,Expr.ofColumns h.1.1) :: t.1.2) :: t.2
  else if a.2.1 = 0 then prepend i .nil s
  else
    let h := pop (i+2) s
    let t := pop (i+1) h.2
    prepend i (Column.ofEntries ((v,Expr.ofColumns h.1.1) :: t.1.2)) t.2

theorem pr_prepend : Primrec (fun z : ℕ × Column × Stack => prepend z.1 z.2.1 z.2.2) := by
  have r := pr_pop.comp (@fst ℕ (Column × Stack) _ _) (snd.comp snd)
  exact Primrec.list_cons.comp (fst.pair ((Primrec.list_cons.comp (fst.comp snd)
    (fst.comp (fst.comp r))).pair (const []))) (snd.comp r)

theorem pr_push : Primrec₂ push := by
  have i := fst.comp (@fst Atom Stack _ _)
  have v := Primrec.succ.comp (snd.comp (snd.comp (@fst Atom Stack _ _)))
  have h := pr_pop.comp (Primrec.succ.comp i) snd
  have t := pr_pop.comp i (snd.comp h)
  have h' := pr_pop.comp (Primrec.succ.comp (Primrec.succ.comp i)) snd
  have t' := pr_pop.comp (Primrec.succ.comp i) (snd.comp h')
  have row := Primrec.list_cons.comp (v.pair (pr_ofColumns.comp (fst.comp (fst.comp h))))
    (snd.comp (fst.comp t))
  have row' := Primrec.list_cons.comp (v.pair (pr_ofColumns.comp (fst.comp (fst.comp h'))))
    (snd.comp (fst.comp t'))
  exact .mk (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp i (const 2)) (const 1))
    (Primrec.list_cons.comp (i.pair ((const []).pair row)) (snd.comp t))
    (Primrec.ite (Primrec.eq.comp (fst.comp (snd.comp fst)) (const 0))
      (pr_prepend.comp (i.pair ((const Column.nil).pair snd)))
      (pr_prepend.comp (i.pair ((pr_ofEntries.comp row').pair (snd.comp t'))))))

def parse (l : List WordAtom) (s : Stack) := (letters l).foldr push s

theorem parse_append (l k : List WordAtom) (s : Stack) :
    parse (l ++ k) s = parse l (parse k s) := by simp [parse,letters]

theorem parse_cons (i j p : ℕ) (l : List WordAtom) (s : Stack) :
    parse (toLex (i,toLex (j,p)) :: l) s = push (i,j,p) (parse l s) := rfl

def Lower (s : Stack) (d : ℕ) : Prop := ∀ t ∈ s, t.1 < d

def place (d : ℕ) (b : Payload) (s : Stack) : Stack :=
  if b = ([],[]) then s else (d,b) :: s

theorem lower_place {d : ℕ} {s : Stack} (h : Lower s d) (b : Payload) :
    Lower (place d b s) (d+1) := by
  unfold place
  split <;> intro t ht
  · exact Nat.lt_succ_of_lt (h t ht)
  · rcases List.mem_cons.mp ht with rfl|ht
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h t ht)

theorem pop_place {d : ℕ} {s : Stack} (h : Lower s d) (b : Payload) :
    pop d (place d b s) = (b,s) := by
  unfold place
  split
  · subst b
    cases s with
    | nil => simp [pop]; exact ite_eq_right_iff.mpr (fun _ => rfl)
    | cons t s => simp [pop,(h t (by simp)).ne]
  · simp [pop]

theorem of_enc_columns (x : BTBMS.Forest) : Expr.ofColumns (enc x).columns = enc x := by
  cases x
  rw [columns,enc_node]
  rfl

mutual
  theorem parse_tree (e : ℕ) (x : BTBMS.Forest) {s : Stack} (h : Lower s (2*e)) :
      parse (wordAt e x) s = place (2*e) ((enc x).columns,[]) s := by
    match x with
    | .node cs => rw [wordAt, columns]; exact parse_cols e cs h
  theorem parse_cols (e : ℕ) (cs : List Col) {s : Stack} (h : Lower s (2*e)) :
      parse (wordCols e cs) s = place (2*e) (cs.map col,[]) s := by
    match cs with
    | [] => simp [wordCols,parse,letters,place]
    | [] :: cs =>
      rw [wordCols,parse_append,parse_cols e cs h,wordCol,parse_cons]
      change push (2*e,0,0) (place (2*e) (cs.map col,[]) s) = _
      simp only [push,Nat.mul_mod_right,Nat.zero_ne_one,if_false,if_true,prepend,pop_place h]
      simp [place,col]; rfl
    | ((p,x) :: c) :: cs =>
      have a := lower_place h (cs.map col,[])
      have b := lower_place a ([],c.map cell)
      rw [wordCols,parse_append,parse_cols e cs h,wordCol,parse_cons,parse_append,
        parse_later e c a,parse_tree (e+1) x (by rw [Nat.mul_succ]; exact b),Nat.mul_succ]
      simp only [push,Nat.mul_mod_right,Nat.zero_ne_one,if_false,Nat.one_ne_zero,
        pop_place b,pop_place a,prepend,pop_place h]
      simp [place,col,cell,of_enc_columns]
  theorem parse_later (e : ℕ) (c : Col) {s : Stack} (h : Lower s (2*e+1)) :
      parse (wordLater e c) s = place (2*e+1) ([],c.map cell) s := by
    match c with
    | [] => simp [wordLater,parse,letters,place]
    | (p,x) :: c =>
      have a := lower_place h ([],c.map cell)
      rw [wordLater,parse_cons,parse_append,parse_later e c h,
        parse_tree (e+1) x (by rw [Nat.mul_succ]; exact a),Nat.mul_succ]
      simp only [push,show (2*e+1)%2 = 1 by omega,if_true,pop_place a,pop_place h]
      simp [place,cell,of_enc_columns]
end

def decode (w : W) := Expr.ofColumns (pop 0 ((groups w).foldr push [])).1.1

theorem pr_decode : Primrec decode := by
  have p := Primrec.list_foldr (h := fun _ z => push z.1 z.2) pr_groups (const [])
    (.mk (pr_push.comp (fst.comp snd) (snd.comp snd)))
  exact pr_ofColumns.comp (fst.comp (fst.comp (pr_pop.comp (const 0) p)))

theorem decode_pack (x : BTBMS.Forest) : decode (pack x) = enc x := by
  have h : Lower [] (2*0) := by simp [Lower]
  rw [decode,pack,groups_flat]
  change Expr.ofColumns (pop (2*0) (parse (wordAt 0 x) [])).1.1 = _
  rw [parse_tree 0 x h,pop_place h]
  exact of_enc_columns _

end R5UpperKernel
