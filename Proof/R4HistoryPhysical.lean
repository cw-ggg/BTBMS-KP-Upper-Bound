import R4HistoryGrammar
import BTBMS.Expansion

/-! The BTBMS sources here use zero-based parents. The implicit dummy row
is always emitted, including for the empty price. -/
set_option autoImplicit false
namespace QB.History.Phys
open BTBMS
variable {u v c t n : Nat} {P U V : Word Nat} {r d : Row Nat}

abbrev NLT := fun x y : Nat => x < y

def left (u : Nat) : Option Nat → Nat
  | none => u
  | some p => u+1+p

def right (u : Nat) : Second Nat → Nat
  | .star => u
  | .label x => x
  | .pos q => u+1+q

def col (u : Nat) (r : Row Nat) : Column :=
  [(left u r.first,.empty),(right u r.second,.empty)]

def height (u : Nat) (U : Word Nat) : BTBMS.Forest := .node ((root :: U).map (col u))

def keyLeft (p : Option Nat) := (true, fstCode p)
def keyRight : Second Nat → Bool × Nat
  | .label x => (false,x)
  | .star => (true,0)
  | .pos q => (true,q+1)

def keyCol (r : Row Nat) : List ((Bool × Nat) × Key) :=
  [(keyLeft r.first,.empty),(keyRight r.second,.empty)]

theorem key_height (h : Supported (· < u) U) :
    relKey u (height u U) = .node ((root :: U).map keyCol) := by
  let f := fun p => if p < u then (false,p) else (true,p-u)
  have aux : ∀ W : Word Nat, Supported (· < u) W →
      Tree.mapCols f (W.map (col u)) = W.map keyCol := by
    intro W hw
    induction W with
    | nil => rfl
    | cons r W ih =>
      have hx : ∀ x, r.second = .label x → x < u := fun x e => hw x ⟨_,List.mem_cons_self,e⟩
      have hw' : Supported (· < u) W :=
        fun x ⟨a,ha,e⟩ => hw x ⟨a,List.mem_cons_of_mem _ ha,e⟩
      rw [List.map_cons,Tree.mapCols,ih hw',List.map_cons]
      congr 1
      rcases r with ⟨_|p,_|_|q⟩ <;>
        simp_all [col,Tree.mapCol,Tree.map,Tree.mapCols,Tree.empty,keyCol,keyLeft,
          keyRight,fstCode,left,right,f,Nat.add_assoc, Nat.add_comm 1]
  unfold relKey height
  rw [Tree.map,aux]
  intro x hx
  obtain ⟨a,ha,e⟩ := hx
  rcases List.mem_cons.mp ha with rfl|ha
  · contradiction
  · exact h x ⟨a,ha,e⟩

theorem keyCol_lt : Tree.cmpCol keyLabelCmp (keyCol r) (keyCol d) = .lt ↔
    rowLT NLT r d := by
  have h : keyLabelCmp (keyRight r.second) (keyRight d.second) = .lt ↔
      secondLT NLT r.second d.second := by
    cases r.second <;> cases d.second <;>
      simp [keyRight,secondLT,NLT,keyLabelCmp,
        show compare true false = .gt from rfl,
        show compare false true = .lt from rfl,Nat.compare_eq_lt]
  rcases r with ⟨_|p,s⟩ <;> rcases d with ⟨_|q,t⟩ <;>
    simp only [keyCol,Tree.cmpCol,Tree.empty,Tree.cmp,Tree.cmpCols,Ordering.then_eq,
      Ordering.then_eq_lt,h] at * <;>
    simp_all [keyLeft,keyLabelCmp,
      fstCode,rowLT,Early,Nat.compare_eq_lt]

theorem keyCol_eq : Tree.cmpCol keyLabelCmp (keyCol r) (keyCol d) = .eq ↔ r = d := by
  rcases r with ⟨_|p,_|_|q⟩ <;> rcases d with ⟨_|p',_|_|q'⟩ <;>
    simp [keyCol,Tree.cmpCol,Tree.empty,Tree.cmp,Tree.cmpCols,Ordering.then_eq_eq,
      keyLeft,keyRight,fstCode,keyLabelCmp,
      show compare true false = .gt from rfl,
      show compare false true = .lt from rfl]

theorem keyCols_lt : Tree.cmpCols keyLabelCmp (U.map keyCol) (V.map keyCol) = .lt ↔
    Below NLT U V := by
  induction U generalizing V with
  | nil => cases V <;> simp [Tree.cmpCols,Below]
  | cons r U ih =>
    cases V with
    | nil => simp [Tree.cmpCols,Below]
    | cons d V =>
      rw [List.map_cons, List.map_cons, Tree.cmpCols, Ordering.then_eq_lt,
        keyCol_lt,keyCol_eq,ih]
      exact List.cons_lex_cons_iff.symm

theorem key_iff (hu : Supported (· < u) U) (hv : Supported (· < v) V) :
    keyCmp (relKey u (height u U)) (relKey v (height v V)) = .lt ↔ Below NLT U V := by
  rw [key_height hu,key_height hv,keyCmp,Tree.cmp,keyCols_lt]
  change List.Lex _ _ _ ↔ _
  rw [List.cons_lex_cons_iff]
  simp [rowLT,root,secondLT,Below]

theorem lower_key {m : Nat} (p : Generated NLT n U) (q : Generated NLT m V)
    (hu : Supported (· < u) U) (hv : Supported (· < v) V) :
    keyCmp (relKey v (height v V)) (relKey u (height u U)) = .lt ↔
      Descent NLT (Visible V) U V :=
  (key_iff hv hu).trans (lower_any natLinear p q)

theorem shift_left (u c t : Nat) (p : Option Nat) :
    shiftVal (u+1+c) t (left u p) = left u (p.map (shift c t)) := by
  cases p <;> simp [shiftVal,left,shift,show ¬ u+1+c ≤ u by omega] <;> split <;> omega

theorem shift_right (h : ∀ x, r.second = .label x → x < u) (c t : Nat) :
    shiftVal (u+1+c) t (right u r.second) = right u (moveSecond id (shift c t) r.second) := by
  generalize r.second = q at *
  cases q with
  | label x =>
    have hx := h x rfl
    simp [shiftVal,right,moveSecond, show ¬ u+1+c ≤ x by omega]
  | star => simp [shiftVal,right,moveSecond, show ¬ u+1+c ≤ u by omega]
  | pos i => simp [shiftVal,right,moveSecond,shift]; split <;> omega

theorem inner_shift (h : ∀ x, r.second = .label x → x < u) (c b i : Nat) :
    Tree.mapCol (shiftVal (u+1+c) (i*b)) (col u r) = col u (copyAt c b i r) := by
  simp only [col,Tree.mapCol,shift_left,shift_right h]; rfl

theorem outer_col (hc : c ≤ u) (t : Nat) (r : Row Nat) :
    Tree.mapCol (shiftVal c t) (col u r) = col (shift c t u) (moveRow (shift c t) id r) := by
  rcases r with ⟨_|p,_|_|q⟩ <;>
    simp [col,Tree.mapCol,Tree.map,Tree.empty,Tree.mapCols,left,right,moveRow,
      moveSecond,shiftVal,shift,hc,show ∀ x, c ≤ u+1+x by omega] <;> omega

theorem outer_shift (hc : c ≤ u) (t : Nat) (U : Word Nat) :
    Tree.map (shiftVal c t) (height u U) = height (shift c t u) (rename (shift c t) U) := by
  have aux : ∀ W : Word Nat, Tree.mapCols (shiftVal c t) (W.map (col u)) =
      (rename (shift c t) W).map (col (shift c t u)) := by
    intro W
    induction W with
    | nil => rfl
    | cons r W ih => rw [List.map_cons,Tree.mapCols,outer_col hc,ih]; rfl
  unfold height
  rw [Tree.map,aux]
  rfl

#print axioms lower_key
#print axioms outer_shift
end QB.History.Phys
