import OrdinalBridge.Cap.Fruit
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.More
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Nested
open Forest (attach After join_eq tail_step)
open scoped Ordinal
noncomputable section
variable {a b u t n c d : ℕ} {V Y Z X : Diagram} {P : Trail}

theorem rows_pre (r : Rows X) (w : V <+: X) : Rows V := by
  intro i p l
  rw [←lineInitial w l p];exact r _ p (l.trans w.length_le)

theorem pin_hi (u : ℕ) (P : Trail) : u+1 < pin u P := by have := span_pos P;unfold pin;omega

theorem paired (ab : a < b) (bu : b ≤ u) (ut : u+1<t) : (cap a b u t).paired (t+1) = b := by
  simp only [Line.paired,cap,List.idxOf_cons_ne _ (show a ≠ t+1 by omega),
    List.idxOf_cons_ne _ (show b ≠ t+1 by omega),List.idxOf_cons_ne _ (show u+1 ≠ t+1 by omega),
    List.idxOf_cons_ne _ (show t ≠ t+1 by omega),List.idxOf_cons_self];rfl

theorem spike_ok (ab : a<b) (bu : b≤u) (ut : u+1<t) (lo : d≤b) :
    ∀ r ∈ spike a b u t, StepUp.RowOK c d r := by
  simp [spike,duo]
  refine ⟨⟨by simp,fun _ => .inr (lo.trans (by exact bu.trans (Nat.le_succ _)))⟩,
    ⟨by simp,fun _ => .inr (lo.trans (by exact bu.trans (Nat.le_succ _)))⟩,?_,fun _ => .inr (show d≤t by omega)⟩
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  exact ⟨⟨1,by decide,by exact Nat.lt_succ_self 2,rfl⟩,by rw [paired ab bu ut];exact lo⟩

theorem body_ok (l : V.length=u) (ab : a<b) (bu : b≤u) (lo : d≤b) (v : ValidTail P)
    (r : Rows (V ++ body a b u P)) : ∀ w ∈ body a b u P, StepUp.RowOK c d w := by
  induction P with
  | nil => rw [body,List.forall_mem_singleton];exact StepUp.row_three ..
  | cons Y P ih =>
    rw [body,←List.append_assoc] at r
    have eq : (V ++ body a b u P).length=u+span P := by rw [List.length_append,l,body_len]
    rw [body]
    refine List.forall_mem_append.mpr ⟨ih (fun _ h => v _ (List.mem_cons_of_mem _ h)) (rows_pre r (List.prefix_append ..)),?_⟩
    rw [←eq]
    have z : Rows ((V ++ body a b u P) ++ spike a b u (pin u P)) := by
      rw [attach,←List.append_assoc] at r;exact rows_pre r (List.prefix_append ..)
    intro w hw
    exact (decoration (v _ (List.mem_cons_self ..)) z (by simp [spike]) (by omega) w hw).elim
      (spike_ok ab bu (pin_hi u P) lo w) id

theorem body_band (lo : d ≤ b) (len : V.length=u)
    (v : ValidTail P) (path : Path IBLP.D (V ++ body a b u P)) :
    ∀ r ∈ body a b u P, StepUp.RowOK c d r := by
  have r := (sound030.ofPath path).rows
  have start : V ++ [⟨1,[a,b,u+1],[]⟩] <+: V ++ body a b u P := by
    suffices ∀ Q : Trail, V ++ [⟨1,[a,b,u+1],[]⟩] <+: V ++ body a b u Q from this _
    intro Q
    induction Q with
    | nil => exact List.prefix_refl _
    | cons W Q ih => rw [body,←List.append_assoc];exact ih.trans (List.prefix_append ..)
  have rs := rows_pre r start
  have f := rs (u+1) (by omega) (by simp [len])
  rw [IBLP.line,Nat.add_sub_cancel,List.getElem?_append_right (by omega),show u-V.length=0 by omega] at f
  have data : Shape ⟨1,[a,b,u+1],[]⟩ (u+1) := f
  have j := data.inc
  simp only [List.pairwise_cons,List.forall_mem_cons] at j
  exact body_ok len (by omega) (by omega) lo v r

theorem cap_kept (l : V.length=t-1) (ab : a<b) (bu : b≤u) (ut : u+1<t)
    (p : V ++ spike a b u t <+: X) : survives X (cap a b u n) (cap a b u t) (t+1) = true := by
  have e : (IBLP.line X (t+1)).pivot=b := by
    obtain ⟨Z,rfl⟩ := p
    rw [List.append_assoc,IBLP.line,Nat.add_sub_cancel,List.getElem?_append_right (by omega),show t-V.length=1 by omega];rfl
  rw [survives,trace,paired ab bu ut,chase,if_neg (by omega),e,show t=t-1+1 by omega,chase,if_pos le_rfl,
    show (cap a b u n).pivot=u+1 by rfl];simp [show ¬ t-1+1 < u by omega]

theorem dry_transfer (l : V.length=u) (ab : a<b) (bu : b≤u) (v : ValidTail P) (r : Rows X)
    (p : V ++ body a b u P <+: X) :
    (body a b u P).map (transfer X (cap a b u n)) =
    (body a b u P).map (pushLine ((cap a b u n).ap X.length)) := by
  induction P with
  | nil => rfl
  | cons Y P ih =>
    rw [body,←List.append_assoc] at p
    have eq : (V ++ body a b u P).length=u+span P := by rw [List.length_append,l,body_len]
    have pre : V ++ body a b u P ++ spike a b u (pin u P) <+: X := by
      rw [attach,←List.append_assoc] at p;exact (List.prefix_append ..).trans p
    have keep := cap_kept (n:=n) (by rw [eq];unfold pin;omega) ab bu (pin_hi u P) pre
    rw [body,List.map_append,List.map_append,ih (fun _ h => v _ (List.mem_cons_of_mem _ h)) ((List.prefix_append ..).trans p),←eq]
    congr 1
    apply List.map_congr_left
    intro w hw
    rcases decoration (a:=a) (b:=u+1) (v _ (List.mem_cons_self ..)) (rows_pre r pre) (by simp [spike]) (by omega) w hw with h|h
    · simp [spike,duo] at h
      rcases h with rfl|rfl|rfl
      · rfl
      · rfl
      rw [transfer,show (cap a b u (pin u P)).marks=[pin u P+1] by rfl,List.filter_cons,keep,if_pos rfl];rfl
    have g (x) (e : x ∈ w.marks) : survives X (cap a b u n) w x = true := by
      rw [survives,List.find?_eq_none.mpr (by
        intro z t
        have zo := (h.1 x e).2.trans_lt (chase_pos t)
        exact fun j => zo.not_gt (of_decide_eq_true j))]
    rw [transfer,List.filter_eq_self.mpr g];rfl

#print axioms body_band
#print axioms dry_transfer
end
end OrdinalBridge.TbmsLower.Higher.Multi.More
