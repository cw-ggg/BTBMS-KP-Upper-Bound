import OrdinalBridge.Cap.Deck
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.More.Deck
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Nested
open Forest (attach After join_eq tail_step)
open Reach.Cross (Foot)
open scoped Ordinal
noncomputable section
variable {a b u t n c d : ℕ} {V Y Z X : Diagram} {P : Trail} {p : Foot}
variable {i : Trail}

theorem packet_copy (g : Reach.Cross.Fits p a) (l : V.length=u) (ab : a < b) (bu : b ≤ u) (v : ValidTail i) (r : Rows (V ++ packet p a b u ([]::i))) :
    copy (V ++ packet p a b u ([]::i)) = (V ++ strip p a b u i) ++ packet p (pin u i) (pin u i+1) (pin u i+1) ([]::i) := by
  let X := V ++ packet p a b u ([]::i)
  let f := (cap a b u (pin u i)).ap X.length
  have len : X.length = pin u i + 2 := by rw [show X=V++_ from rfl,List.length_append,packet_len,span,List.length_nil];unfold pin;omega
  have x : f a = pin u i := by
    unfold f; rw [Line.ap,show (cap a b u (pin u i)).minPt=a by rfl,show (cap a b u (pin u i)).pivot=u+1 by rfl,
      if_neg (by omega),if_neg (by omega)];simp [cap,Line.atN]
  have y : f b = pin u i+1 := by
    unfold f; rw [Line.ap,show (cap a b u (pin u i)).minPt=a by rfl,show (cap a b u (pin u i)).pivot=u+1 by rfl,
      if_neg (by omega),if_neg (by omega)]
    simp only [cap,List.idxOf_cons_ne _ ab.ne,List.idxOf_cons_self];rfl
  have h (m : ℕ) (hm : u < m) : f m = m+(span i+2) := by
    unfold f;rw [Line.ap,show (cap a b u (pin u i)).minPt=a by rfl,show (cap a b u (pin u i)).pivot=u+1 by rfl,
      if_neg (by omega),if_pos (show u+1 ≤ m from hm),len];unfold pin;omega
  have e : active X = cap a b u (pin u i) := by unfold X;rw [packet_empty,←List.append_assoc,lastLine]
  have d : X.drop ((cap a b u (pin u i)).pivot-1) = packet p a b u ([]::i) := List.drop_left' (show V.length=u+1-1 by omega)
  have prev : X.dropLast = V ++ strip p a b u i := by unfold X;rw [packet_empty,←List.append_assoc,List.dropLast_concat]
  change copy X = _
  rw [copy,e,d,prev,transfer_packet g l ab bu (by intro Y h;rcases List.mem_cons.mp h with rfl|j;exact Path.ofPrefix List.nil_prefix;exact v _ j) r (List.prefix_refl _),move (f:=f) g (fun _ ha => if_pos ha) h,x,y,
    show u+(span i+2)=pin u i+1 by unfold pin;omega]

theorem raw (g : Reach.Cross.Fits p a) (l : V.length = u) (ab : a < b) (bu : b ≤ u) (v : ValidTail i) (r : IBLP.Frame (V ++ packet p a b u ([]::i))) (n : ℕ) :
    (copies (V ++ packet p a b u ([]::i)) n).dropLast = (V ++ strip p a b u i) ++ runDeck p i (pin u i) n := by
  induction n generalizing V a b u with
  | zero => rw [copies,packet_empty,←List.append_assoc,List.dropLast_concat,runDeck,List.append_nil]
  | succ n ih =>
    have up : Reach.Cross.Fits p (pin u i) := by have := pin_hi u i;unfold Reach.Cross.Fits at *;omega
    have z := r.each 1
    change IBLP.Frame (copy (V ++ packet p a b u ([]::i))) at z
    rw [packet_copy g l ab bu v r.rows] at z
    rw [Link.copies_tail,packet_copy g l ab bu v r.rows,ih up (by rw [List.length_append,strip_len];unfold pin;omega)
      (Nat.lt_succ_self _) le_rfl z,runDeck,List.append_assoc (V ++ strip p a b u i)]

#print axioms packet_copy
#print axioms raw
end
end OrdinalBridge.TbmsLower.Higher.Multi.More.Deck
