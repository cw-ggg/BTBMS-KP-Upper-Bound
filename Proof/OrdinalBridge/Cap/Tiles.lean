import OrdinalBridge.Cap.Forest

/-! Moving and copying decorated trees in the original iBLP expansion. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Forest
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j h t u : ℕ} {C : Env X} {V B Y A : Diagram}

theorem head_slide {c : ℕ} (a : Head h t u B) (l : 1 < c) (j : c ≤ u+1) (N i : ℕ) :
    Head (slide c N i h) (slide c N i t) (u+i*N) (B.map (pushLine (slide c N i))) := by
  have p : slide c N i (u+1) = u+i*N+1 := by rw [slide,if_neg (by omega)];omega
  have f : slide c N i 1 = 1 := if_pos l
  have g : slide c N i 0 = 0 := if_pos (by omega)
  cases a with
  | first => simp only [pushLine,List.map_cons,List.map_nil,g,f,p];exact .first _
  | pair => simp only [pushLine,List.map_cons,List.map_nil,g,f,p];exact .pair ..
  | triple _ _ _ pt =>
    simp only [lead,pushLine,List.map_cons,List.map_nil,g,f,p]
    exact .triple _ _ _ (by unfold slide;split <;> omega)

theorem attach_slide {c : ℕ} (j : c ≤ u+1) (N i : ℕ) :
    (attach u B Y).map (pushLine (slide c N i)) =
    attach (u+i*N) (B.map (pushLine (slide c N i))) Y := by
  have f : slide c N i ∘ (fun x => if x = 0 then u+1 else u+B.length+x) =
      fun x => if x = 0 then u+i*N+1 else u+i*N+B.length+x := by
    funext x; simp only [Function.comp_apply,slide];split_ifs <;> omega
  rw [attach,List.map_append,attach,List.length_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply,pushLine,List.map_map,f]

theorem Tree.slide_copy {c : ℕ} (r : Tree W k q h t u y z T B) (l : 1 < c) (j : c ≤ u+1) (N i : ℕ) :
    Tree W k q (slide c N i h) (slide c N i t) (u+i*N) y z T (B.map (pushLine (slide c N i))) := by
  induction r with
  | tip a e => exact .tip (head_slide a l j _ _) e
  | @add t u y z v S T J B A Y r w b a m n =>
    have s := n (show c ≤ u+B.length+1 by omega)
    rw [show slide c N i (u+1) = u+i*N+1 by rw [slide,if_neg (by omega)];omega] at s
    rw [List.map_append,attach_slide (by omega),show u+B.length+i*N = u+i*N+B.length by omega] at *
    simpa only [List.length_map] using Tree.add (m j) (by simpa using s) b a

theorem rename (r : Rows (V ++ B)) (nz : B ≠ []) :
    (socket V B r nz).ren = pushLine (fun i => if i = 0 then V.length+1 else V.length+B.length+i) := by
  let s := socket V B r nz
  have e : s.addr = fun i => if i = 0 then V.length+1 else V.length+B.length+i := by
    funext i
    cases i with
    | zero => rfl
    | succ i => rw [Link.succ];simp [s,socket]
  change pushLine s.addr = _
  rw [e]

theorem join_eq (r : Rows (V ++ B)) (nz : B ≠ []) (Y : Diagram) :
    (socket V B r nz).join Y = V ++ attach V.length B Y := by
  rw [Link.join,rename,attach,←List.append_assoc];rfl

theorem tail_step (nz : B ≠ []) (py : Path IBLP.D Y) (ny : Y ≠ [])
    (p : Path IBLP.D (V ++ attach V.length B Y)) (n : ℕ) :
    0 < (active (V ++ attach V.length B Y)).pivot ∧
    ∃ r : ℕ, op (V ++ attach V.length B Y) (n+2) = series V (attach V.length B (op Y (n+2))) (r+1) := by
  have pref : V ++ B <+: V ++ attach V.length B Y := by
    rw [attach,←List.append_assoc];exact List.prefix_append _ _
  have r := (sound030.ofPath (p.trans (Path.ofPrefix pref))).rows
  rw [←join_eq r nz] at p ⊢
  constructor
  · rw [Link.pivot_join _ (sound030.ofPath py) ny]
    cases (active Y).pivot with
    | zero => exact Nat.zero_lt_succ _
    | succ j => rw [Link.succ];omega
  by_cases cut : (active Y).pivot = 0
  · refine ⟨n+1,?_⟩
    rw [flat_cases r nz py ny cut p n,rename,show op Y (n+2) = Y.dropLast by simp [op,cut]];rfl
  exact ⟨0,by rw [pos_tail _ py (Nat.pos_of_ne_zero cut),join_eq,series_one]⟩

theorem head_op (a : Head h (V.length+1) (V ++ B).length A) (nz : B ≠ []) (r : Rows (V ++ B))
    (p : Path IBLP.D (V ++ B ++ A)) (i : ℕ) :
    op (V ++ B ++ A) (i+2) = (socket V B r nz).rep (i+2) := by
  cases a <;> (try unfold lead at *) <;> apply Beyond.repeat_op _ p List.dropLast_concat (by rw [lastLine];rfl) <;>
    funext n <;> rw [lastLine] <;> cases n with
    | zero => rfl
    | succ n => rw [Link.succ];simp [socket,Line.ap,Line.minPt,Line.pivot,Line.atN,Line.count];omega

theorem head_pos (a : Head h (V.length+1) (V ++ B).length A) : 0 < (active (V ++ B ++ A)).pivot := by
  cases a <;> (try unfold lead) <;> rw [lastLine] <;> exact Nat.zero_lt_succ _

#print axioms tail_step
#print axioms head_op
end
end OrdinalBridge.TbmsLower.Higher.Multi.Forest
