import OrdinalBridge.Cap.DeckCopy
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.More.Deck
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Nested
open Forest (attach After join_eq tail_step)
open Reach.Cross (Foot)
open scoped Ordinal
noncomputable section
variable {a b u t n c d : ℕ} {V Y Z X : Diagram} {P : Trail} {p : Foot}

theorem packet_father (l : V.length=u) : (IBLP.line (V ++ packet p a b u P) (u+1)).father ≤ b := by
  induction P with
  | nil => rw [lineApp V _ l 0];exact le_rfl
  | cons Y P ih =>
    rw [packet,←List.append_assoc,lineInitial (List.prefix_append ..) (by rw [List.length_append,packet_len];have := span_pos P;omega) (by omega)]
    exact ih

theorem packet_clean (g : Reach.Cross.Fits p a) (ab : a < b) (bu : b ≤ u) (h : (IBLP.line V p.d).father ≤ p.h) (l : V.length=u) (q : Clean V) (v : ValidTail P) (r : Rows (V ++ packet p a b u P)) :
    Clean (V ++ packet p a b u P) := by
  induction P with
  | nil =>
    refine clean_line q r ⟨by simp [header,Kind,Line.count],by simp [header],fun _ => ?_⟩
    change (IBLP.line (V ++ _) p.d).father ≤ p.h
    unfold Reach.Cross.Fits at g
    rw [lineInitial (List.prefix_append ..) (by omega) (by omega)];exact h
  | cons Y P ih =>
    have eq : (V ++ packet p a b u P).length=u+span P := by rw [List.length_append,l,packet_len]
    rw [packet,←List.append_assoc,←eq] at r ⊢
    have rs : Rows (V ++ packet p a b u P ++ spike a b u (pin u P)) := by
      rw [attach,←List.append_assoc] at r;exact rows_pre r (List.prefix_append ..)
    have cleanSpike : Clean (V ++ packet p a b u P ++ spike a b u (pin u P)) := by
      rw [spike,←List.append_assoc] at rs ⊢
      have rp := rows_pre rs (List.prefix_append ..)
      have hd := ih (fun _ h => v _ (List.mem_cons_of_mem _ h)) (rows_pre rp (List.prefix_append ..))
      refine clean_line (clean_duo (by rw [eq];unfold pin;omega) (pin_hi u P) hd rp (packet_father l)) rs
        ⟨by simp [cap,Kind,Line.count],by simp [cap],fun _ => ?_⟩
      change (IBLP.line (_ ++ _ ++ _) (pin u P)).father ≤ u+1
      rw [List.append_assoc,pin,lineApp (V ++ packet p a b u P) _ eq 0];exact le_rfl
    have py := v _ (List.mem_cons_self ..)
    rw [←join_eq rs (by simp [spike])]
    exact Link.join_clean _ cleanSpike (sound030.ofPath py).rows (clean py)

theorem strip_clean (g : Reach.Cross.Fits p a) (ab : a < b) (bu : b ≤ u) (h : (IBLP.line V p.d).father ≤ p.h) (l : V.length=u) (q : Clean V) (v : ValidTail P) (r : Rows (V ++ strip p a b u P)) :
    Clean (V ++ strip p a b u P) := by
  rw [strip,←List.append_assoc] at r ⊢
  exact clean_duo (by rw [List.length_append,packet_len,l];unfold pin;omega) (pin_hi u P)
    (packet_clean g ab bu h l q v (rows_pre r (List.prefix_append ..))) r (packet_father l)

theorem run_clean (g : Reach.Cross.Fits p u) (h : (IBLP.line V p.d).father ≤ p.h) (l : V.length=u+1) (q : Clean V) (v : ValidTail P) (r : Rows (V ++ runDeck p P u n)) :
    Clean (V ++ runDeck p P u n) := by
  induction n generalizing V u with
  | zero => simpa [runDeck]
  | succ n ih =>
    rw [runDeck,←List.append_assoc] at r ⊢
    have k := pin_hi (u+1) P
    refine ih (by unfold Reach.Cross.Fits at *;omega) ?_ (by rw [List.length_append,l,strip_len];unfold pin;omega)
      (strip_clean g (Nat.lt_succ_self _) le_rfl h l q v (rows_pre r (List.prefix_append ..))) r
    unfold Reach.Cross.Fits at g
    rw [lineInitial (List.prefix_append ..) (by omega) (by omega)];exact h

theorem packet_op (g : Reach.Cross.Fits p a) (h : (IBLP.line V p.d).father ≤ p.h) (l : V.length=u) (ab : a<b) (bu : b≤u) (v : ValidTail P)
    (path : Path IBLP.D (V ++ packet p a b u ([]::P))) (n : ℕ) :
    op (V ++ packet p a b u ([]::P)) (n+2) = V ++ strip p a b u P ++ runDeck p P (pin u P) (n+1) := by
  have pos : 0 < (active (V ++ packet p a b u ([]::P))).pivot := by rw [packet_empty,←List.append_assoc,lastLine];exact Nat.zero_lt_succ _
  have f : IBLP.Frame (V ++ packet p a b u ([]::P)) := ⟨(sound030.ofPath path).ready pos,(sound030.ofPath path).rows⟩
  have r := (f.each (n+1)).rows.dropLast
  rw [raw g l ab bu v f] at r
  have start : Clean (V ++ strip p a b u P) := by
    rw [packet_empty,←List.append_assoc] at path;exact clean (path.trans (Path.append _ _))
  rw [expand_op pos,expand,raw g l ab bu v f,
    show (V ++ packet p a b u ([]::P)).length-1 = (V ++ strip p a b u P).length by simp [packet_empty],List.drop_left,
    show (V ++ packet p a b u ([]::P)).dropLast = V ++ strip p a b u P by rw [packet_empty,←List.append_assoc,List.dropLast_concat]]
  have k := pin_hi u P
  refine dry (run_clean (by unfold Reach.Cross.Fits at *;omega) ?_ (by rw [List.length_append,l,strip_len];unfold pin;omega) start v r) r _
  unfold Reach.Cross.Fits at g
  rw [lineInitial (List.prefix_append ..) (by omega) (by omega)];exact h

#print axioms packet_clean
#print axioms packet_op
end
end OrdinalBridge.TbmsLower.Higher.Multi.More.Deck
