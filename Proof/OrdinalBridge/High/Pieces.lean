import OrdinalBridge.High.Static

/-! Lists of rooted blocks attached to the same first row. The single-row
and two-row cases share the proof about tails, including arbitrary marks. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open scoped Ordinal
open Beyond (Brick Valid)
noncomputable section

structure Piece where
  rows : ℕ → ℕ → Diagram
  width : ℕ
  pos : 0 < width
  size : ∀ h u, (rows h u).length = width
  move : ∀ {c u}, 1 < c → c ≤ u+1 → ∀ h L i,
    (rows h u).map (pushLine (slide c L i)) = rows (slide c L i h) (u+i*L)

def single : Piece where
  rows := Beyond.row
  width := 1
  pos := by decide
  size := by intros;rfl
  move := by
    intro c u l j h L i
    exact Beyond.slide_seat l j h L i []

def duo (h u : ℕ) : Diagram :=
  [⟨2,[0,1,h,u+1],[]⟩,⟨3,[0,1,h,u+1,u+2],[]⟩]

def double : Piece where
  rows := duo
  width := 2
  pos := by decide
  size := by intros;rfl
  move := by
    intro c u l j h L i
    simp [duo,pushLine,slide,l,show 0 < c by omega,show ¬u+1 < c by omega,show ¬u+2 < c by omega]
    all_goals omega

variable (P : Piece) (B : Brick) {V X Y : Diagram} {m : List Diagram} {a θ : Ordinal.{0}}

theorem Piece.nz (h u : ℕ) : P.rows h u ≠ [] :=
  List.length_pos_iff.mp ((P.size h u).symm ▸ P.pos)

def pack (h u : ℕ) (Y : Diagram) := P.rows h u ++ Y.map (pushLine fun t => if t = 0 then u+1 else u+P.width+t)

theorem shift_pack {c u : ℕ} (l : 1 < c) (j : c ≤ u+1) (h L i : ℕ) (Y : Diagram) :
    (pack P h u Y).map (pushLine (slide c L i)) = pack P (slide c L i h) (u+i*L) Y := by
  have f : slide c L i ∘ (fun t => if t = 0 then u+1 else u+P.width+t) =
      fun t => if t = 0 then u+i*L+1 else u+i*L+P.width+t := by
    funext t; simp only [Function.comp_apply,slide];split_ifs <;> omega
  rw [pack,List.map_append,P.move l j,pack,List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply,pushLine,List.map_map,f]

def parts (V : Diagram) (m : List Diagram) : Diagram :=
  m.foldl (fun U Y => U ++ pack P (V.length+1) (V.length+U.length) Y) (B.part V)

theorem snoc (V : Diagram) (m : List Diagram) (Y : Diagram) :
    parts P B V (m++[Y]) = parts P B V m ++ pack P (V.length+1) (V.length+(parts P B V m).length) Y := by
  rw [parts,List.foldl_append];rfl

theorem len (V X : Diagram) (m : List Diagram) : (parts P B X m).length = (parts P B V m).length := by
  induction m using List.reverseRecOn with
  | nil => exact B.size V X
  | append_singleton m Y ih => simp [snoc,pack,P.size,ih]

theorem nonempty (V : Diagram) (m : List Diagram) : parts P B V m ≠ [] := by
  cases m using List.reverseRecOn with
  | nil => exact B.nz V
  | append_singleton m Y => simp [snoc,pack,P.nz]

def build (m : List Diagram) : Brick where
  part V := parts P B V m
  nz V := nonempty P B V m
  size V X := len P B V X m
  shift := by
    intro V X v L i e
    induction m using List.reverseRecOn with
    | nil => exact B.shift v L i e
    | append_singleton m Y ih =>
      rw [snoc,List.map_append,ih,snoc,shift_pack P (by omega) (by omega)]
      rw [len P B V X,e,slide,if_neg (by omega)]
      congr 2 <;> omega

theorem lastPack (V : Diagram) (m : List Diagram) (Y : Diagram) :
    V ++ parts P B V (m++[Y]) = (V ++ parts P B V m) ++ pack P (V.length+1) (V ++ parts P B V m).length Y := by
  rw [snoc,←List.append_assoc,List.length_append]

theorem pack_name {U : Diagram} {h : ℕ} (r : Rows (U ++ P.rows h U.length)) :
    (socket U (P.rows h U.length) r (P.nz _ _)).ren =
      pushLine (fun t => if t = 0 then U.length+1 else U.length+P.width+t) := by
  let s := socket U (P.rows h U.length) r (P.nz _ _)
  have e : s.addr = fun t => if t = 0 then U.length+1 else U.length+P.width+t := by
    funext t
    cases t with
    | zero => rfl
    | succ t => rw [Link.succ];simp [s,socket,P.size]
  change pushLine s.addr = _
  rw [e]

theorem pack_join {U : Diagram} {h : ℕ} (r : Rows (U ++ P.rows h U.length)) (Y : Diagram) :
    U ++ pack P h U.length Y = (socket U (P.rows h U.length) r (P.nz _ _)).join Y := by
  rw [Link.join,pack_name,pack,←List.append_assoc];rfl

theorem pack_series (v : 0 < V.length) (m : List Diagram) (Y : Diagram) (n : ℕ) :
    let U := V ++ parts P B V m
    series U (pack P (V.length+1) U.length Y) n = V ++ parts P B V (m ++ List.replicate n Y) := by
  intro U
  have l : V.length < U.length := by
    have b := List.length_pos_iff.mpr (nonempty P B V m)
    rw [show U = V ++ parts P B V m from rfl,List.length_append];omega
  induction n with
  | zero => simp [series,U]
  | succ n ih =>
    rw [List.replicate_succ',←List.append_assoc,lastPack,←ih,series,tile,
      shift_pack P (by omega) le_rfl,series_len,slide,if_pos (by omega)]

theorem pack_step (v : 0 < V.length) (py : Path IBLP.D Y) (ny : Y ≠ [])
    (p : Path IBLP.D (V ++ parts P B V (m++[Y]))) (n : ℕ) :
    0 < (active (V ++ parts P B V (m++[Y]))).pivot ∧
    ∃ d : ℕ, d = (if (active Y).pivot = 0 then n+2 else 1) ∧ op (V ++ parts P B V (m++[Y])) (n+2) =
      V ++ parts P B V (m ++ List.replicate d (op Y (n+2))) := by
  let U := V ++ parts P B V m
  rw [lastPack] at p ⊢
  have sub : U ++ P.rows (V.length+1) U.length <+: U ++ pack P (V.length+1) U.length Y := by
    rw [pack,←List.append_assoc];exact List.prefix_append _ _
  have r := (sound030.ofPath (p.trans (Path.ofPrefix sub))).rows
  rw [pack_join P r] at p ⊢
  constructor
  · rw [Link.pivot_join _ (sound030.ofPath py) ny]
    cases (active Y).pivot with
    | zero => exact Nat.zero_lt_succ _
    | succ j => rw [Link.succ];omega
  by_cases cut : (active Y).pivot = 0
  · refine ⟨n+2,(if_pos cut).symm,?_⟩
    rw [flat_cases r (P.nz _ _) py ny cut p n,pack_name,show op Y (n+2) = Y.dropLast by simp [op,cut]]
    exact pack_series P B v m _ _
  refine ⟨1,(if_neg cut).symm,?_⟩
  rw [pos_tail _ py (Nat.pos_of_ne_zero cut),←pack_join P r,List.replicate_one,lastPack]

theorem strict (p : Path IBLP.D (V ++ parts P B V m)) : R V < R (V ++ parts P B V m) := by
  apply proper_lt (sound030.ofPath p) (List.prefix_append _ _)
  intro eq
  have := congrArg List.length eq
  rw [List.length_append] at this
  have := List.length_pos_iff.mpr (nonempty P B V m)
  omega

#print axioms pack_step
end
end OrdinalBridge.TbmsLower.Higher
