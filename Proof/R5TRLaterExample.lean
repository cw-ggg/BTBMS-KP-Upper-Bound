import R5TRLaterRange
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
namespace R5TRLater.Example
open R5TRTrack R5TRLastWord R5TRSplit R5WCode Encodable Denumerable
open TBMS.Native (Expr Column)
noncomputable section

def middle : BTBMS.Forest := .node [[], [(0,.empty),(0,.empty),(0,.empty)]]
def last : BTBMS.Forest := .node [[], [(0,.empty),(0,.empty)], [(1,.empty),(1,.empty)]]

open BTBMS (expand seed branch tailLayer tailLayerCols tailLayerCol)

theorem firstStep : BTBMS.expand (BTBMS.seed 2) 2 = some middle := by
  simp only [expand,middle,seed,branch,BTBMS.Tree.empty,BTBMS.Tree.cols,tailLayer,tailLayerCols,tailLayerCol]
  rfl
theorem secondStep : BTBMS.expand middle 2 = some last := by
  have t : tailLayer middle = 0 := by
    simp only [middle,BTBMS.Tree.empty,tailLayer,tailLayerCols,tailLayerCol]
    rfl
  unfold expand
  rw [t]
  let l : BTBMS.Column := [(0,.empty),(0,.empty)]
  have app (r c i) : BTBMS.rootAppendingStart [] r c i = 0 := by rw [BTBMS.rootAppendingStart,List.map_nil,BTBMS.scanCount]
  simp [middle,BTBMS.Tree.cols,BTBMS.isSpecial,BTBMS.rootLayer,BTBMS.rootLayerAux,BTBMS.rootAt,
    BTBMS.lastEntry?,BTBMS.skipLayers, BTBMS.tailNum,BTBMS.leftCount,app]
  change BTBMS.Tree.node [BTBMS.Tree.mapCol (BTBMS.shiftVal 0 0) [],
    BTBMS.Tree.mapCol (BTBMS.shiftVal 0 0) l, BTBMS.Tree.mapCol (BTBMS.shiftVal 0 1) l] = last
  simp only [l,BTBMS.Tree.empty,BTBMS.Tree.mapCol,BTBMS.Tree.map,BTBMS.Tree.mapCols]
  rfl
theorem reached : BTBMS.IsStd last := .expand 2 (.expand 2 (.seed 2) firstStep) secondStep

def x := R4Validity.enc last
def addr (i : ℕ) : Addr := ([],i)
def bare (k : ℕ) : Column := (.snoc (.snoc .nil k .nil) k .nil)

theorem colOne : column x (addr 1) = some (bare 1) := by
  simp only [x,column_enc,last,address,addr,BTBMS.Tree.colAt,BTBMS.Tree.forestAt,
    Option.bind_some,BTBMS.Tree.cols,List.getElem?_cons_succ,List.getElem?_cons_zero,
    Option.map_some,R4Validity.col,List.map_cons,List.map_nil,R4Validity.cell,R4Validity.enc_empty]
  rfl
theorem colTwo : column x (addr 2) = some (bare 2) := by
  simp only [x,column_enc,last,address,addr,BTBMS.Tree.colAt,BTBMS.Tree.forestAt,
    Option.bind_some,BTBMS.Tree.cols,List.getElem?_cons_succ,List.getElem?_cons_zero,
    Option.map_some,R4Validity.col,List.map_cons,List.map_nil,R4Validity.cell,R4Validity.enc_empty]
  rfl

theorem returns {i : ℕ} (col : column x (addr (i+1)) = some (bare (i+1))) :
    Link U (encode x) (encode (addr (i+1))) (encode (addr i)) := by
  refine ⟨encode (bare (i+1)),i+1,0,i,?_,?_,rfl,?_⟩
  · rw [program_std,pair_std,prod_std,ofNat_encode,ofNat_encode,col]; rfl
  · rw [program_std,program_std,ofNat_encode,ofNat_encode,cut_drop]; rfl
  rw [program_std,pair_std,prod_std,ofNat_encode,ofNat_nat]
  simp [resolve,address,addr,BTBMS.ColAddr.resolve,BTBMS.ColAddr.resolveAux,tuple,succ_std]

theorem links : Link U (encode x) (encode (addr 1)) (encode (addr 0)) ∧
    Link U (encode x) (encode (addr 2)) (encode (addr 1)) := ⟨returns colOne,returns colTwo⟩

theorem noHeight (j : ℕ) : ¬InHeight U (U.pair (encode (addr 1)) j) (encode (addr 2)) := by
  unfold InHeight
  action_std
  simp [heightPath,addr]

theorem columns : x.columns = [.nil,bare 1,bare 2] := by
  simp only [x,R4Validity.columns,last,BTBMS.Tree.cols,List.map_cons,List.map_nil,
    R4Validity.col,R4Validity.cell,R4Validity.enc_empty]
  rfl

theorem body : trunk U (encode x) (encode (addr 1)) = encode (Expr.ofColumns [bare 2]) := by
  unfold R5TRLastWord.trunk part levelAt untilAt parentAt readCol
  have eq : U.right (encode (addr 1)) = 1 := U.right_pair (encode ([] : Route)) 1
  rw [eq]
  action_std
  change encode (portion x 2 (boundary x 1 (lead (source x 1)))) = _
  unfold portion boundary exits source
  rw [columns]
  rfl

theorem slots (i : ℕ) (k : ℕ) (H : Expr) (v : slot x (addr 1,i) = some (k,H)) : H = .nil := by
  rw [slot,colOne,Option.bind_some] at v
  obtain ⟨h,t⟩ := List.getElem?_eq_some_iff.mp v
  have p := t ▸ List.getElem_mem h
  change (k,H) ∈ [(1,Expr.nil),(1,Expr.nil)] at p
  simp at p
  exact p.2

open R5UpperSeeds (move)

theorem history : move (Nat.pair (R5UpperSeeds.start 2) 2) (encode (R4Validity.enc middle)) ∧
    move (Nat.pair (encode (R4Validity.enc middle)) 2) (encode x) := by
  simp only [move,Nat.unpair_pair,R5UpperSeeds.start,← R4Validity.enc_seed,ofNat_encode,x]
  have h : BTBMS.IsStd middle := .expand 2 (.seed 2) firstStep
  rw [R4Validity.fs_eq (BTBMS.Closure.std_inL (.seed 2)),firstStep,
    R4Validity.fs_eq (BTBMS.Closure.std_inL h),secondStep]
  simp [R4Validity.enc_nil,middle,seed,BTBMS.Tree.cols]

theorem rootClosed : column x (addr 0) = some .nil ∧ cut .nil = [] := by
  rw [x,column_enc,cut_drop]; exact ⟨rfl,rfl⟩

/-- Both candidate source heights and the true returned height are empty. -/
theorem noStrict : slot x (addr 2,skip (bare 2)) = some (2,.nil) ∧
    ∀ i k H, slot x (addr 1,i) = some (k,H) → ¬R5TRRank.grade .nil < R5TRRank.grade H := by
  constructor
  · rw [slot,colTwo]; rfl
  intro i k H v
  rw [slots _ _ _ v]
  exact lt_irrefl _

end
end R5TRLater.Example
