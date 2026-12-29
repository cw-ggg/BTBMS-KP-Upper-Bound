import R5NewPositionFreeze

/-! 共用第 7 点的七行列及第 12 点的原版嵌套。 -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OrdinalBridge
open R5KBandsIterate hiding series
open R5TriLower (via limitGraph limit_path)
open R5KPriceRanks.Moving (C)
open scoped Ordinal
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

def base := front Further.root J
def unit := sector 7 11
def lineLimit := latch base unit
def nested := (base ++ unit) ++ lead 7 12 18
def suffix := [2,0,0,3,0,0,1,2,1,2,1,2,1,2,0,2,0,0,2,0,0,0] ++ List.replicate 11 1

theorem word : fromLimit 0 (R5TriLower.stem ++ suffix) = nested := by cbv

theorem word' : fromLimit 0 (R5TriLower.stem ++ R5TriLower.branch) = lineLimit := by
  have h : R5TriLower.stem ++ R5TriLower.branch = (R5TriLower.stem ++ suffix) ++ [1] := rfl
  rw [h];unfold fromLimit run
  have w := word
  unfold fromLimit run at w
  rw [List.foldl_append,w];cbv

theorem np : Path D nested := word ▸ via _
theorem lp : Path D lineLimit := word' ▸ via _

def seq (i : ℕ) := series base unit i

theorem line_step (i : ℕ) : op lineLimit (i+2) = seq (i+2) := full_latch lp i

theorem line_cofinal : R lineLimit = ⨆ i, R (seq (i+2)) := limit_latch lp

theorem increasing : StrictMono (fun i => R (seq (i+2))) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have p := (sound030.ofPath lp).next (i+3)
  rw [line_step (i+1),seq,series] at p
  apply proper_lt p (List.prefix_append ..)
  intro e
  have h := congrArg List.length e
  rw [List.length_append,tile,List.length_map,show unit.length=7 by rfl] at h
  omega

def socket := TR.socket base unit (sound030.ofPath (np.trans (Path.append _ _))).rows (by decide)

theorem actual (i : ℕ) : op nested (i+2) = socket.rep (i+2) :=
  Forest.head_op (.triple 7 _ _ (by decide)) (by decide) (sound030.ofPath (np.trans (Path.append _ _))).rows np i

theorem reached (i : ℕ) : Path D (socket.rep i) := by
  match i with
  | 0 => exact Path.ofPrefix List.nil_prefix
  | 1 =>
    rw [Link.rep_next,show socket.rep 0=[] from rfl,Link.join_empty]
    exact np.trans (Path.append _ _)
  | i+2 => rw [←actual];exact np.next _ ((sound030.ofPath np).always _)

theorem join (Y : Diagram) : socket.join Y = front (extend Y Further.root) J := by
  rw [split,socket,Forest.join_eq];rfl

theorem cofinal : R nested = ⨆ i, R (socket.rep (i+2)) := by
  rw [expand_lim (sound030.ofPath np) (by decide)]
  simp_rw [actual]

theorem strict : StrictMono (fun i => R (socket.rep i)) := by
  have ext (i : ℕ) : socket.rep i <+: socket.rep (i+1) ∧ (socket.rep i).length < (socket.rep (i+1)).length := by
    induction i with
    | zero => exact ⟨List.nil_prefix,by decide⟩
    | succ i ih =>
      rw [Link.rep_next socket (i+1),Link.rep_next socket i]
      constructor
      · suffices ∀ A B, A <+: B → socket.join A <+: socket.join B from this _ _ ih.1
        rintro A B ⟨U,rfl⟩
        simp only [Link.join,List.map_append,←List.append_assoc]
        exact List.prefix_append ..
      rw [Link.size,Link.size socket (socket.join (socket.rep i)),←Link.rep_next]
      exact Nat.add_lt_add_left ih.2 _
  apply strictMono_nat_of_lt_succ
  exact fun i => proper_lt (sound030.ofPath (reached _)) (ext i).1
    (fun h => (ext i).2.ne (congrArg List.length h))

theorem inside {t p E : C} (e : Anchor 2 t p E) : R nested ≤ pos ord p := by
  have h : R J < pos ord p := YNext.Omega.J_upper.trans_lt (Root.starts ord e.down.down)
  have bound (i : ℕ) : R (socket.rep i) < pos ord p := by
    induction i with
    | zero => change R [] < _;rw [rank_empty];exact bot_le.trans_lt h
    | succ i ih =>
      have u := reached (i+1)
      rw [Link.rep_next,join] at u ⊢
      exact freeze e (by decide) h (reached i) ih u
  rw [cofinal]
  exact Ordinal.iSup_le fun i => (bound (i+2)).le

open R5KLowerRestart.FairRun (graph)

theorem ceiling : R nested < endpoint ord 9 := by
  letI := ord
  obtain ⟨v,⟨p,m,e⟩,t⟩ := R5KGraphCeiling.atFloor ord 9
  have sm : v < graph.a := (typein_lt_typein _).mp
    (t.trans_lt ((R5KGraphCeiling.below ord _).trans_le (R5KGraphCeiling.upper ord)))
  let a : C := ⟨p,m.trans sm⟩
  let b : C := ⟨v,sm⟩
  exact (inside (anchor (k:=2) (p:=a) (E:=b) e)).trans_lt
    ((R5KGraphCeiling.subrank ord a).trans_lt (((typein_lt_typein _).mpr m).trans_eq t))

theorem result :
    letI := R5TRExtraComplete.globalWO
    R limitGraph < R lineLimit ∧ R lineLimit < R nested ∧ R nested < R U ∧
    R nested < endpoint ord 9 ∧ endpoint ord 9 < Θ ∧ Θ < A ∧
    A < typein BTBMS.Std.lt R5KLowerGap.tip ∧ typein BTBMS.Std.lt R5KLowerGap.tip < type BTBMS.Std.lt := by
  have u : Path D U := R5TriLower.words.2.1 ▸ below_run (.here D) [1,1]
  exact ⟨(rank_lt_iff R5TriLower.limit_path lp).mpr (by decide +kernel),
    (rank_lt_iff lp np).mpr (by decide +kernel),(rank_lt_iff np u).mpr (by decide +kernel),ceiling,
    R5KGraphCeiling.below ord _,R5KGraphCeiling.strict ord,R5TriLower.position.2.2.2.2⟩

#print axioms word
#print axioms cofinal
#print axioms result
end
end OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
