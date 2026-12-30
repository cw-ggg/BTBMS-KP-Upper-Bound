import R5NewPositionGraph

/-! 把十九行图中末十三行的秩比较从固定前缀推广到任意非空前缀。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace R5Band
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OrdinalBridge
open OrdinalBridge.TbmsLower.Higher.Multi
open OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open R5KBandsIterate
open R5KPriceRanks.Moving (C)
variable {V : Diagram} {p t E : C}

def block : Next.Root where
  body u := (grow Further.root).body u ++ lead (u+1) (u+6) (u+12)
  nz := by intro u;simp [lead]
  move := by
    intro u n f l
    have h (i : ℕ) (p : 0 < i) : f (u+i) = u+n+i := by rw [l.high _ (by omega)];omega
    rw [List.map_append,(grow Further.root).move l]
    simp only [lead,List.map_cons,List.map_nil,pushLine,l.zero,l.one,h 1 (by decide),h 6 (by decide),
      show f (u+12+1) = u+n+12+1 from h 13 (by decide)]

def trunk (V : Diagram) := front Further.root V
def crown (V : Diagram) := sector (V.length+1) (trunk V).length

theorem identity (V : Diagram) : front block V =
    (trunk V ++ crown V) ++ lead (V.length+1) ((trunk V).length+1) (trunk V ++ crown V).length := by
  have a : (trunk V).length = V.length+5 := by rw [trunk,front,List.length_append];rfl
  have b : (trunk V ++ crown V).length = V.length+12 := by rw [List.length_append,a];rfl
  rw [b,a,front]
  simp only [block,grow]
  unfold crown trunk front
  simp only [List.length_append,List.append_assoc]

theorem initial : front block J = nested := rfl

variable (w : Path IBLP.D (front block V))

theorem trunk_path (h : Path IBLP.D (front block V)) : Path IBLP.D (trunk V ++ crown V) := by
  rw [identity] at h;exact h.trans (Path.append _ _)

def linkAt (h : Path IBLP.D (front block V)) :=
  TR.socket (trunk V) (crown V) (sound030.ofPath (trunk_path h)).rows (by simp [crown,sector])

include w

theorem actual (n : ℕ) : op (front block V) (n+2) = (linkAt w).rep (n+2) := by
  have h := identity V ▸ w
  rw [identity]
  exact Forest.head_op (.triple _ _ _ (Nat.succ_pos _)) (by simp [crown,sector])
    (sound030.ofPath (trunk_path w)).rows h n

theorem reached (i : ℕ) : Path IBLP.D ((linkAt w).rep i) := by
  match i with
  | 0 => exact Path.ofPrefix List.nil_prefix
  | 1 => rw [Link.rep_next,show (linkAt w).rep 0=[] from rfl,Link.join_empty];exact trunk_path w
  | i+2 => rw [←actual];exact w.next _ ((sound030.ofPath w).always _)

theorem join (Y : Diagram) : (linkAt w).join Y = front (extend Y Further.root) V := by
  rw [split];exact Forest.join_eq (sound030.ofPath (trunk_path w)).rows (by simp [crown,sector]) Y

theorem cofinal : R (front block V) = ⨆ i, R ((linkAt w).rep (i+2)) := by
  have a : 0 < (active (front block V)).pivot := by
    rw [identity];exact Forest.head_pos (.triple _ _ _ (Nat.succ_pos _))
  rw [expand_lim (sound030.ofPath w) a]
  simp_rw [actual w]

theorem inside (a : Anchor 2 t p E) (l : 0 < V.length) (v : R V < pos ord p) :
    R (front block V) ≤ pos ord p := by
  have bound (i : ℕ) : R ((linkAt w).rep i) < pos ord p := by
    induction i with
    | zero => change R [] < _;rw [rank_empty];exact bot_le.trans_lt v
    | succ i ih =>
      have u := reached w (i+1)
      rw [Link.rep_next,join] at u ⊢
      exact freeze a l v (reached w i) ih u
  rw [cofinal w];exact Ordinal.iSup_le fun i => (bound (i+2)).le

end R5Band
