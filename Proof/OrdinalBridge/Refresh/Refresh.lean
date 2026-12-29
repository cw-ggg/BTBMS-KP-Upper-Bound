import OrdinalBridge.Payments.Checks
import OrdinalBridge.Capacity

/-! Refresh a fan after an arbitrary strict decrease of the second diagram.
The smaller joined diagram is physically retained as the restart prefix. -/
set_option autoImplicit false
namespace WeakRelay.LinkFair.Refresh
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR YNext
variable {V X Y Z : Diagram}

abbrev attach (Y : Diagram) := Broot.join Y

theorem lift_path (py : Path D Y) (p : Path D (attach Y)) (d : Path Y Z) :
    Path (attach Y) (attach Z) := by
  induction d with
  | here => exact .here _
  | @next Z d n _ ih =>
    by_cases nz : Z = []
    · subst Z
      have e : op [] n = [] := by rw [op,if_pos (Or.inr (by rfl))]; rfl
      rwa [e]
    by_cases c : (active Z).pivot = 0
    · rw [op,if_pos (Or.inr c),attach,attach,←Broot.drop nz]
      exact ih.trans (Path.ofPrefix (List.dropLast_prefix _))
    rw [attach,attach,←pos_tail Broot (py.trans d) (Nat.pos_of_ne_zero c)]
    exact ih.next _ ((sound030.ofPath (p.trans ih)).always _)

theorem first (pz : Path D Z) (ne : Z ≠ []) : J <+: attach Z := by
  have u := first_line (sound030.ofPath pz) (clean pz) (List.length_pos_iff.mpr ne)
  cases Z with
  | nil => contradiction
  | cons x xs =>
    change x = _ at u
    subst x
    exact ⟨xs.map Broot.ren,rfl⟩

abbrev gate (V : Diagram) := V ++ [two 4 (V.length+1)]

/-- The second tile's first leaf is enough to request row 4. -/
theorem to_gate (py : Path D Y) (p : Path D (attach Y)) (pz : Path D Z) (lt : R Z < R Y) :
    Path (attach Y) (gate (attach Z)) := by
  obtain ⟨W,d,nw,t,rfl⟩ := OrdinalBridge.Graft.successor_path py pz lt
  have e := lift_path py p d
  let A := W.dropLast.map Broot.ren
  let L := [quad 2 3 4 5] ++ A
  have l : attach W.dropLast = four ++ L := by
    change (four ++ [quad 2 3 4 5]) ++ A = _
    rw [List.append_assoc]
  have eq : attach W = latch four L := by
    rw [attach,flat_tip _ (py.trans d) nw t]
    change attach W.dropLast ++ [link 5 ((attach W.dropLast).length+1)] = _
    rw [l];rfl
  rw [eq] at e
  have w := p.trans e
  have f := e.next 2 ((sound030.ofPath w).always _)
  rw [full_latch w 0,series,series_one,←l] at f
  let C := quad 2 3 4 ((attach W.dropLast).length+1)
  have sub : attach W.dropLast ++ [C] <+: attach W.dropLast ++ tile four L 1 := by
    have hi : (attach W.dropLast).length = 4+L.length := by rw [l,List.length_append];rfl
    have m : pushLine (slide (four.length+1) L.length 1) (quad 2 3 4 5) = C := by
      simp only [C,hi,quad,pushLine,List.map_cons,List.map_nil,show four.length=4 from rfl,
        slide,if_pos (by decide : 2<4+1),if_pos (by decide : 3<4+1),if_pos (by decide : 4<4+1),
        if_neg (by decide : ¬5<4+1),one_mul]
      rw [show 5+L.length=4+L.length+1 by omega]
    refine ⟨A.map (pushLine (slide (four.length+1) L.length 1)),?_⟩
    rw [List.append_assoc,←m];rfl
  have r := f.trans (Path.ofPrefix sub)
  have a : OK (attach W.dropLast) C := p.trans r
  have h : 4 < (attach W.dropLast).length + 1 := by rw [l,List.length_append];change 4<4+_+1;omega
  exact r.trans (Seek.point a (by simp [C,quad] : 4 ∈ C.pts) h).reads

abbrev main (V : Diagram) := three 2 3 (V.length+1)
abbrev localGate (V : Diagram) := latch (V++[main V]) [quad 2 3 (V.length+1) (V.length+2)]

def stem := J.take 3

theorem gate_local (p : Path D (gate V)) (h : J <+: V) : Path (gate V) (localGate V) := by
  obtain ⟨Q,rfl⟩ := h
  let L := [three 2 3 4,quad 2 3 4 5,two 5 6] ++ Q
  have l : J ++ Q = stem ++ L := rfl
  have eq : gate (J ++ Q) = latch stem L := by rw [gate,l];rfl
  have w : Path D (latch stem L) := eq ▸ p
  have f : Path (gate (J++Q)) (op (latch stem L) 2) := by
    rw [eq];exact (Path.here _).next _ ((sound030.ofPath w).always _)
  rw [full_latch w 0,series,series_one,←l] at f
  apply f.trans
  apply Path.ofPrefix
  have hi : (J++Q).length=3+L.length := by rw [l,List.length_append];rfl
  let g := pushLine (slide (stem.length+1) L.length 1)
  have t : localGate (J++Q) = (J++Q) ++ [g (three 2 3 4),g (quad 2 3 4 5),g (two 5 6)] := by
    simp only [localGate,latch,main,List.length_append,List.length_singleton,List.append_assoc,
      List.cons_append,List.nil_append,g,three,quad,WF030.two,link,pushLine,List.map_cons,List.map_nil,
      show stem.length=3 from rfl,slide,if_pos (by decide : 2<3+1),if_pos (by decide : 3<3+1),
      if_neg (by decide : ¬4<3+1),if_neg (by decide : ¬5<3+1),if_neg (by decide : ¬6<3+1),one_mul]
    rw [List.length_append] at hi
    have a : 4+L.length=J.length+Q.length+1 := by omega
    have b : 5+L.length=J.length+Q.length+2 := by omega
    have c : 6+L.length=J.length+Q.length+1+1+1 := by omega
    rw [a,b,c];rfl
  refine ⟨Q.map g,?_⟩
  rw [t,List.append_assoc];rfl

theorem fan_series (V : Diagram) (l : 4 ≤ V.length) (n : ℕ) :
    series (V++[main V]) [quad 2 3 (V.length+1) (V.length+2)] n =
      V ++ fan 2 3 (V.length+1) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [series,ih,fan,←List.append_assoc]
    simp only [tile,List.length_append,List.length_singleton,quad,pushLine,List.map_cons,List.map_nil,
      slide,if_pos (by omega : 2<V.length+1+1),if_pos (by omega : 3<V.length+1+1),
      if_pos (by omega : V.length+1<V.length+1+1),if_neg (by omega : ¬ V.length+2<V.length+1+1),mul_one]
    rw [show V.length+2+n=V.length+1+n+1 by omega]

theorem refresh (py : Path D Y) (p : Path D (attach Y)) (pz : Path D Z) (ne : Z ≠ [])
    (lt : R Z < R Y) (n : ℕ) :
    Path (attach Y) (attach Z ++ fan 2 3 ((attach Z).length+1) (n+2)) := by
  have t := first pz ne
  have e := to_gate py p pz lt
  have u := e.trans (gate_local (p.trans e) t)
  have w := p.trans u
  have g := u.next (n+2) ((sound030.ofPath w).always _)
  have h : 6 ≤ (attach Z).length := t.length_le
  rw [full_latch w,fan_series _ (by omega)] at g
  exact g

theorem start : fromLimit 0 [3,0,1,1,2] = attach B ∧ Path D (attach B) ∧ R (attach B) < R U := by
  have e : op U 2 = attach B := U_at 0
  have c : fromLimit 0 [3,0,1,1,2] = op U 2 := congrArg (fun X => op X 2) U_eq
  rw [←e]
  exact ⟨c,U_path.next _ ((sound030.ofPath U_path).always _),step_lt (sound030.ofPath U_path) ⟨by decide,2,rfl⟩⟩

#print axioms lift_path
#print axioms to_gate
#print axioms gate_local
#print axioms fan_series
#print axioms refresh
#print axioms start
end WeakRelay.LinkFair.Refresh
