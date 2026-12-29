import R5KLowerPriceLetter

/-! At owner v use codes 0, r+1, v+k+1 for f, parameter r<v,
and the string of k+2 repeats.  Only r<u occurs in prices at u. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5KLowerPrice
open BTBMS QB.History.Phys
open R4Validity (enc enc_snoc enc_empty col_snoc cell)
open KCheck.UnderK.Second (bare two)
open TBMSY.BTBMS.NER
open TBMSY.BTBMS.NER.Raw (Generated)
variable {O D : List Column} {S P : Column} {v a b p y : Nat}

def repeats (v k : Nat) : Column := List.replicate k (v,Tree.empty)

def digits (v : Nat) : Nat → Column
  | 0 => repeats v 1
  | i+1 => if i < v then [(v,.empty),(i,.empty)] else repeats v (i-v+2)

def glyph (v i : Nat) : Forest := .node [digits v i]

def code (x : Nat × Forest) : Nat :=
  let l := x.2.cols.headD []
  match l with
  | _ :: a :: t => a.1+t.length+1
  | _ => 0

theorem read (p v i : Nat) : code (p,glyph v i) = i := by
  cases i with
  | zero => rfl
  | succ i =>
    unfold code glyph
    rw [digits]; split
    · rfl
    simp [Tree.cols,repeats,List.replicate_succ]; omega

theorem raw_repeats (v k : Nat) : (R4Validity.col (repeats v k)).entries =
    List.replicate k (v+1,TBMS.Native.Expr.nil) := by
  simp [R4Validity.entries,repeats,cell,enc_empty]

theorem repeated (v k : Nat) : R4Lower.Shell v (R4Validity.col (repeats v (k+1))) := by
  rw [R4Lower.Shell,raw_repeats,List.replicate_succ]
  refine ⟨⟨_,rfl⟩,?_⟩
  intro e he
  rcases List.mem_cons.mp he with rfl|h
  · rfl
  rw [(List.mem_replicate.mp h).2]

theorem prefix_code {i : Nat} (le : i ≤ v) :
    digits v (i+1) = [(v,.empty),(i,.empty)] := by
  rw [digits]; split
  · rfl
  rw [show i=v by omega,Nat.sub_self]; rfl

theorem encode (v i : Nat) : enc (glyph v i) = letter (R4Validity.col (digits v i)) := by
  rw [glyph,R4Validity.enc_node]; rfl

theorem ctrl_prefix {l : Column} {s : TBMS.Native.Column} {z : Nat}
    {f g : R4Lower.Frame} {src : TBMS.Native.Expr}
    (h : R5KLowerPrice.On f g src (letter (R4Validity.col l))) (gen : Generated src)
    (e : s.entries ++ [(z+1,TBMS.Native.Expr.nil)] <+: (R4Validity.col l).entries) :
    On f g src (ctrl s z) := by
  obtain ⟨t,ht⟩ := e
  exact h.clip gen (.slot (b:=.nil) (cs:=[]) (es:=t) rfl (by rw [← ht,List.append_assoc]; rfl)
    (.empty _))

theorem static {f g : R4Lower.Frame} {u : Nat} {src : TBMS.Native.Expr}
    (A : R4Lower.Donors f u) (B : Rows g (u+1) v)
    (gen : Generated src) (h : On f g src (enc (glyph v a))) (lt : b < a) :
    R4Prefix.Path (f.put (spare g (enc (glyph v b)))) src := by
  rw [encode] at h ⊢
  apply split A B gen
  obtain _|i := a
  · omega
  have init : On f g src (ctrl (bare (v+1)) (min i v)) := by
    apply ctrl_prefix h gen
    rcases le_or_gt i v with le|gt
    · rw [prefix_code le,min_eq_left le]
      rw [R4Validity.entries]; simp [cell,enc_empty,bare,TBMS.Native.Column.entries]
    rw [digits,if_neg (by omega),min_eq_right gt.le,raw_repeats,List.replicate_succ,List.replicate_succ]
    exact ⟨_,rfl⟩
  cases b with
  | zero =>
    have e : R4Validity.col (digits v 0) = bare (v+1) := by
      rw [digits,repeats,List.replicate_one,show [(v,Tree.empty)] = [] ++ [(v,.empty)] by rfl,
        col_snoc,enc_empty]; rfl
    rw [e]
    exact finish A B (R4Lower.Shell.one v) gen init (min_le_right _ _)
  | succ j =>
    rw [digits]; split
    next hj =>
      have e : R4Validity.col [(v,.empty),(j,.empty)] = two (v+1) (j+1) := by
        rw [show [(v,Tree.empty),(j,.empty)] = ([] ++ [(v,.empty)]) ++ [(j,.empty)] by rfl,
          col_snoc,col_snoc,enc_empty]; rfl
      rw [e]
      exact write_label A B gen init (min_le_right _ _) (by omega)
    next hj =>
      apply finish A B (repeated v (j-v+1)) gen (z:=v) _ le_rfl
      apply ctrl_prefix h gen
      rw [digits,if_neg (by omega),raw_repeats,raw_repeats]
      refine ⟨List.replicate (i-j-1) (v+1,TBMS.Native.Expr.nil),?_⟩
      rw [← List.replicate_one (a:=(v+1,TBMS.Native.Expr.nil)),← List.replicate_add,
        ← List.replicate_add,show j-v+1+1+1+(i-j-1)=i-v+2 by omega]

def host (u : Nat) (D : List Column) := u+1+D.length

def inner (D : List Column) (P : Column) (p : Nat) := rawFrame D P p

def entry (u : Nat) (D : List Column) (P : Column) (p a : Nat) :=
  P ++ [(p,glyph (host u D) a)]

theorem prepare (A : Stable O S y)
    (B : Rows (inner D P p) (O.length+1) (host O.length D)) (lt : b < a)
    (std : IsStd (frame O S y (D ++ [entry O.length D P p a]))) :
    Reach (frame O S y (D ++ [entry O.length D P p a]))
      (frame O S y (D ++ [control (entry O.length D P p b) p])) := by
  apply reach_of_raw std
  have gen := R4Validity.generated_of_std std
  simp only [enc_frame,entry,QB.History.Phys.control,enc_snoc,col_snoc,enc_empty] at gen ⊢
  exact static A B gen (show On _ _ _ (enc (glyph _ a)) from Relation.ReflTransGen.refl) lt

end R5KLowerPrice
