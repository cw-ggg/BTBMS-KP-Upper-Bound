import R5KLowerPriceBridge

/-! Uniform seed addresses, with the owner fixed in advance. -/
set_option autoImplicit false
namespace R5KLowerPrice.Bridge
open BTBMS QB.History.Phys R5KLowerRestart
open R5KLowerGap (price address follow_raw)
variable {n : Nat} {k q : Key}

def plus : Forest := frame [[]] [] 0 (top 1)

def tau (i : Nat) := single i (i+2+5)

def ready := out [[]] [] 0 (tau 1)

def stackCol (i : Nat) : Column := [(i,price (i+1) 6)]

def supply (n : Nat) := [] :: (List.range n).map stackCol

def atPrice (n : Nat) (k : Key) : Forest := .node (supply n ++ [[(n,decode (n+1) k)]])

def withControl (n : Nat) (k : Key) : Forest :=
  .node (supply n ++ [[(n,decode (n+1) k),(n,.empty)]])

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem start : follow (seed 4) (address.take 20) = some plus := by
  apply follow_raw _ (.seed 4)
  rw [R4Validity.enc_seed]
  change TBMSY.BTBMS.NER.Raw.walk _ _ = some (R4Validity.enc (.node [[],[(0,price 1 7)]]))
  simp only [price,R4Validity.enc_node,List.map_cons,List.map_nil,R4Validity.col,R4Validity.cell,
    R4Validity.enc_empty,List.replicate_succ,List.replicate_zero]
  decide +kernel

theorem first_lower : NonemptyReach plus ready := by
  exact Site.beginMove.extend seed_stable (single_heads 1 _)
    (follow_std (.seed 4) start)

private def generate (i : Nat) (Z : Forest) : Forest :=
  .node (Tree.mapCol (shiftVal 0 (i-1)) [(0,price 1 6)] :: Z.cols)

private theorem emitted (n : Nat) (Z : Forest) :
    (iterDown generate n Z).cols = (List.range n).map stackCol ++ Z.cols := by
  induction n generalizing Z with
  | zero => rfl
  | succ n ih =>
    rw [iterDown,ih,List.range_succ,List.map_append,List.append_assoc]
    simp [generate,stackCol,price,Tree.cols,Tree.mapCol,Tree.map,Tree.mapCols,shiftVal,
      Tree.empty,List.replicate_succ,Nat.add_comm]; omega

theorem emit (n : Nat) : expand ready n = some (.node (supply n)) := by
  change expand (.node [[],[(0,price 1 6),(0,.empty)]]) n = _
  simp [expand,tailLayer,tailLayerCols,tailLayerCol,Tree.cols,Tree.empty,isSpecial,rootLayer,
    rootLayerAux,rootAt,skipLayers,tailNum,leftCount,lastEntry?,rootAppendingStart,scanCount,
    replaceAt,ascendReplace,Tree.mapCol]
  change [] :: (iterDown generate n Tree.empty).cols = _
  rw [emitted]; simp [supply,Tree.empty,Tree.cols]

theorem supply_len (n : Nat) : (supply n).length = n+1 := by simp [supply]

theorem supply_stable (n : Nat) : Stable (supply n) [] n := by
  unfold Stable rawFrame
  rw [supply_len]
  refine ⟨by simp [R4Validity.columns,Tree.cols,supply_len],by omega,?_,?_,.inl ⟨rfl,rfl⟩⟩
  · simp [R4Validity.columns,Tree.cols,supply,R4Validity.col_nil]
  intro i hi l
  obtain _|i := i
  · omega
  have lt : i<n := by omega
  exact ⟨R4Validity.col (stackCol i),by simp [R4Validity.columns,Tree.cols,supply,lt],
    R4Validity.enc (price (i+1) 6),[],by rw [R4Validity.entries]; rfl,
    R4Validity.col [(i+1,.node [[(i+2,.empty)]])],_,_,[],
    by rw [R4Validity.columns]; rfl,by rw [R4Validity.entries]; rfl⟩

theorem supply_last (n : Nat) : Tree.node (supply (n+1)) = frame (supply n) [] n (tau (n+1)) := by
  have eq : Tree.node (tau (n+1)) = price (n+1) 6 := by
    unfold tau single glyph
    rw [digits,digits,if_neg (by omega),show n+1+2+4-(n+1+2)=4 by omega]
    rfl
  simp [supply,List.range_succ,frame,stackCol,eq]

theorem issued (h : Certificate (n+1) k) :
    Reach (.node (supply (n+1))) (atPrice n k) := by
  obtain ⟨D,g,e,_⟩ := liftFrom h (⟨id,strictMono_id,fun _ l => l⟩ : Site (n+1) (n+1))
  change key _ _ = rename id _ at e
  rw [unit] at e
  have eq : decode (n+1) k = Tree.node D := by rw [← e]; exact printing _ _
  have st := IsStd.expand _ (first_lower.reach.std (follow_std (.seed 4) start)) (emit (n+1))
  rw [supply_last] at st ⊢
  rw [atPrice,eq]
  have r : Run (supply n).length (tau (n+1)) D := by rw [supply_len]; exact g
  exact run_exec r (supply_stable _) st

/-- The first twenty digits are fixed, and the choice of owner is literal.
The witness v lowers k to q with a spare bare head. -/
theorem addresses (h : Certificate (n+1) k) (l : Certificate (n+1) q) (lt : q < k) :
    ∃ r w v, r ≠ [] ∧ v ≠ [] ∧ follow plus r = some ready ∧
      follow (seed 4) (address.take 20 ++ r ++ (n+1)::w) = some (atPrice n k) ∧
      follow (atPrice n k) v = some (withControl n q) := by
  obtain ⟨r,nr,f⟩ := first_lower
  obtain ⟨w,e⟩ := issued h
  have g : follow (seed 4) (address.take 20 ++ r ++ (n+1)::w) = some (atPrice n k) := by
    rw [follow_append,follow_append,start,Option.bind_some,f,Option.bind_some,follow,emit,
      Option.bind_some,e]
  have p := decoded_lower (k:=k) (q:=q) (supply_stable n)
    (by rw [supply_len]; exact h) (by rw [supply_len]; exact l) lt
  rw [supply_len] at p
  obtain ⟨v,nv,t⟩ := p (follow_std (.seed 4) g)
  exact ⟨r,w,v,nr,nv,f,g,t⟩

#print axioms addresses
end R5KLowerPrice.Bridge
