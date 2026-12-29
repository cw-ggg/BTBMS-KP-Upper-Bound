import OrdinalBridge.Cap.FruitCopy
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.More
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Nested
open Forest (attach After join_eq tail_step)
open scoped Ordinal
noncomputable section
variable {a b u t n c d : ℕ} {V Y Z X : Diagram} {P : Trail}

theorem clean_line {r : Line} (q : Clean X) (s : Rows (X ++ [r])) (h : Settled (X ++ [r]) r) : Clean (X ++ [r]) := by
  intro i p l
  by_cases b : i ≤ X.length
  · have r := rows_pre s (List.prefix_append ..)
    rw [lineInitial (List.prefix_append ..) b p]
    exact settled_move (r _ p b) (q i p b) (fun _ u v => lineInitial (List.prefix_append ..) (v.trans b) u)
  rw [List.length_append,List.length_singleton] at l
  rw [show i=X.length+1 by omega,lineApp X [r] rfl 0];exact h

theorem clean_duo (l : X.length=t-1) (h : u+1<t) (q : Clean X) (r : Rows (X ++ duo a b u t))
    (f : (IBLP.line X (u+1)).father ≤ b) : Clean (X ++ duo a b u t) := by
  change Rows (X ++ ([_] ++ [_])) at r
  rw [←List.append_assoc] at r
  change Clean (X ++ ([_] ++ [_]))
  rw [←List.append_assoc]
  refine clean_line (clean_line q (rows_pre r (List.prefix_append ..)) ⟨by simp [Kind,Line.count],by simp,fun _ => ?_⟩) r
    ⟨by simp [Kind,Line.count],by simp,fun _ => ?_⟩
  · change (IBLP.line (X ++ _) (u+1)).father ≤ b
    rw [lineInitial (List.prefix_append ..) (by omega) (by omega)];exact f
  change (IBLP.line (X ++ _ ++ _) (u+1)).father ≤ b
  rw [List.append_assoc,lineInitial (List.prefix_append ..) (by omega) (by omega)];exact f

theorem body_father (l : V.length=u) : (IBLP.line (V ++ body a b u P) (u+1)).father ≤ b := by
  induction P with
  | nil => rw [lineApp V _ l 0];exact le_rfl
  | cons Y P ih =>
    rw [body,←List.append_assoc,lineInitial (List.prefix_append ..) (by rw [List.length_append,body_len];have := span_pos P;omega) (by omega)]
    exact ih

theorem body_clean (l : V.length=u) (q : Clean V) (v : ValidTail P) (r : Rows (V ++ body a b u P)) :
    Clean (V ++ body a b u P) := by
  induction P with
  | nil => exact clean_line q r ⟨by simp [Kind,Line.count],by simp,by simp⟩
  | cons Y P ih =>
    have eq : (V ++ body a b u P).length=u+span P := by rw [List.length_append,l,body_len]
    rw [body,←List.append_assoc,←eq] at r ⊢
    have rs : Rows (V ++ body a b u P ++ spike a b u (pin u P)) := by
      rw [attach,←List.append_assoc] at r;exact rows_pre r (List.prefix_append ..)
    have cleanSpike : Clean (V ++ body a b u P ++ spike a b u (pin u P)) := by
      rw [spike,←List.append_assoc] at rs ⊢
      have rp := rows_pre rs (List.prefix_append ..)
      have hd := ih (fun _ h => v _ (List.mem_cons_of_mem _ h)) (rows_pre rp (List.prefix_append ..))
      refine clean_line (clean_duo (by rw [eq];unfold pin;omega) (pin_hi u P) hd rp (body_father l)) rs
        ⟨by simp [cap,Kind,Line.count],by simp [cap],fun _ => ?_⟩
      change (IBLP.line (_ ++ _ ++ _) (pin u P)).father ≤ u+1
      rw [List.append_assoc,pin,lineApp (V ++ body a b u P) _ eq 0];exact le_rfl
    have py := v _ (List.mem_cons_self ..)
    rw [←join_eq rs (by simp [spike])]
    exact Link.join_clean _ cleanSpike (sound030.ofPath py).rows (clean py)

theorem bare_clean (l : V.length=u) (q : Clean V) (v : ValidTail P) (r : Rows (V ++ bare a b u P)) :
    Clean (V ++ bare a b u P) := by
  rw [bare,←List.append_assoc] at r ⊢
  exact clean_duo (by rw [List.length_append,body_len,l];unfold pin;omega) (pin_hi u P)
    (body_clean l q v (rows_pre r (List.prefix_append ..))) r (body_father l)

theorem stream_clean (l : V.length=u+1) (q : Clean V) (v : ValidTail P) (r : Rows (V ++ stream P u n)) :
    Clean (V ++ stream P u n) := by
  induction n generalizing V u with
  | zero => simpa [stream]
  | succ n ih =>
    rw [stream,←List.append_assoc] at r ⊢
    exact ih (by rw [List.length_append,l,bare_len];unfold pin;omega)
      (bare_clean l q v (rows_pre r (List.prefix_append ..))) r

theorem bundle_op (l : V.length=u) (ab : a<b) (bu : b≤u) (v : ValidTail P)
    (p : Path IBLP.D (V ++ body a b u ([]::P))) (n : ℕ) :
    op (V ++ body a b u ([]::P)) (n+2) = V ++ bare a b u P ++ stream P (pin u P) (n+1) := by
  have pos : 0 < (active (V ++ body a b u ([]::P))).pivot := by rw [body_empty,←List.append_assoc,lastLine];exact Nat.zero_lt_succ _
  have f : IBLP.Frame (V ++ body a b u ([]::P)) := ⟨(sound030.ofPath p).ready pos,(sound030.ofPath p).rows⟩
  have r := (f.each (n+1)).rows.dropLast
  rw [raw l ab bu v f] at r
  have start : Clean (V ++ bare a b u P) := by
    rw [body_empty,←List.append_assoc] at p;exact clean (p.trans (Path.append _ _))
  rw [expand_op pos,expand,raw l ab bu v f,
    show (V ++ body a b u ([]::P)).length-1 = (V ++ bare a b u P).length by simp [body_empty],List.drop_left,
    show (V ++ body a b u ([]::P)).dropLast = V ++ bare a b u P by rw [body_empty,←List.append_assoc,List.dropLast_concat]]
  exact dry (stream_clean (by rw [List.length_append,l,bare_len];unfold pin;omega) start v r) r _

#print axioms body_clean
#print axioms bundle_op
end
end OrdinalBridge.TbmsLower.Higher.Multi.More
