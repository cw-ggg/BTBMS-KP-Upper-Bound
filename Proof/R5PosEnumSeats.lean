import R5PosEnumClosure
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 10000000
noncomputable section
namespace R5Pos.EnumGraph
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO
open OrdinalBridge.TbmsLower.Beyond (seat Brick Bounded Starts Valid row seat_join seat_name
  slide_seat bound_next block_fp repeat_op mass_reach op_le)
open scoped Ordinal
open R5Pos.Enum (Base)
variable {V X Y : Diagram} {m : List Diagram} {a θ : Ordinal.{0}} {F : Base} {b : Brick}

def block (b : Brick) (V : Diagram) (P : List Diagram) : Diagram :=
  P.foldl (fun U Y => U ++ seat (V.length+1) (V.length+U.length) Y) (b.part V)

theorem snoc (b : Brick) (V : Diagram) (P : List Diagram) (Y : Diagram) :
    block b V (P++[Y]) = block b V P ++ seat (V.length+1) (V.length+(block b V P).length) Y := by
  rw [block,List.foldl_append];rfl

theorem len (b : Brick) (V X : Diagram) (P : List Diagram) : (block b X P).length = (block b V P).length := by
  induction P using List.reverseRecOn with
  | nil => exact b.size V X
  | append_singleton P Y ih => simp [snoc,seat,ih]

theorem ne (b : Brick) (V : Diagram) (P : List Diagram) : block b V P ≠ [] := by
  cases P using List.reverseRecOn with
  | nil => exact b.nz V
  | append_singleton P Y => simp [snoc,seat]

theorem move (v : 0 < V.length) (L i : ℕ) (eq : X.length = V.length+i*L) :
    (block b V m).map (pushLine (slide (V.length+1) L i)) = block b X m := by
  induction m using List.reverseRecOn with
  | nil => exact b.shift v L i eq
  | append_singleton m Y ih =>
    rw [snoc,List.map_append,ih,snoc,slide_seat (by omega) (by omega)]
    rw [len b V X,eq,slide,if_neg (by omega)]
    congr 2 <;> omega

def asBrick (b : Brick) (P : List Diagram) : Brick :=
  ⟨fun V => block b V P,fun V => ne b V P,fun V X => len b V X P,move⟩

theorem block_next (b : Brick) (V : Diagram) (m : List Diagram) : V ++ block b V (m++[[]]) =
    (V ++ block b V m) ++ [⟨2,[0,1,V.length+1,(V ++ block b V m).length+1],[]⟩]  := by
  rw [snoc,←List.append_assoc,List.length_append];rfl

theorem cap_eq (b : Brick) (V : Diagram) (m : List Diagram) : V ++ block b V (m++[[]]) = OrdinalBridge.TbmsLower.Beyond.cap V (asBrick b m) := block_next b V m

theorem endSeat (b : Brick) (V : Diagram) (P : List Diagram) (Y : Diagram) :
    V ++ block b V (P++[Y]) = (V ++ block b V P) ++ seat (V.length+1) (V ++ block b V P).length Y := by
  rw [snoc,←List.append_assoc,List.length_append]

theorem seat_series (b : Brick) (v : 0 < V.length) (P : List Diagram) (Y : Diagram) (n : ℕ) :
    let U := V ++ block b V P
    series U (seat (V.length+1) U.length Y) n = V ++ block b V (P ++ List.replicate n Y) := by
  intro U
  let W := seat (V.length+1) U.length Y
  have l : V.length < U.length := by
    have l0 := List.length_pos_iff.mpr (ne b V P)
    rw [show U = V ++ block b V P from rfl,List.length_append];omega
  induction n with
  | zero => simp [series,U]
  | succ n ih =>
    rw [List.replicate_succ',←List.append_assoc,endSeat,←ih,series,tile,
      slide_seat (by omega) le_rfl,series_len,slide,if_pos (by omega)]

theorem seat_step (v : 0 < V.length) (py : Path IBLP.D Y) (ny : Y ≠ [])
    (p : Path IBLP.D (V ++ block b V (m++[Y]))) (n : ℕ) :
    0 < (active (V ++ block b V (m++[Y]))).pivot ∧
    ∃ d : ℕ, d = (if (active Y).pivot = 0 then n+2 else 1) ∧ op (V ++ block b V (m++[Y])) (n+2) =
      V ++ block b V (m ++ List.replicate d (op Y (n+2))) := by
  let U := V ++ block b V m
  rw [endSeat] at p ⊢
  have sub : U ++ row (V.length+1) U.length <+: U ++ seat (V.length+1) U.length Y := by
    rw [seat,←List.append_assoc];exact List.prefix_append _ _
  have r := (sound030.ofPath (p.trans (Path.ofPrefix sub))).rows
  rw [seat_join r] at p ⊢
  constructor
  · rw [Link.pivot_join _ (sound030.ofPath py) ny]
    cases (active Y).pivot with
    | zero => exact Nat.zero_lt_succ _
    | succ j => rw [Link.succ];omega
  by_cases cut : (active Y).pivot = 0
  · refine ⟨n+2,(if_pos cut).symm,?_⟩
    rw [flat_cases r (by simp [row]) py ny cut p n,seat_name,show op Y (n+2) = Y.dropLast by simp [op,cut]]
    exact seat_series b v m _ _
  refine ⟨1,(if_neg cut).symm,?_⟩
  rw [pos_tail _ py (Nat.pos_of_ne_zero cut),←seat_join r, List.replicate_one,endSeat]

#print axioms seat_step

end R5Pos.EnumGraph
