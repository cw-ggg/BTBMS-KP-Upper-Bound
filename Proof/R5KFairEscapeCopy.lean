import R5KFairEscapeReturn

/-! Two actual copies of one source instance with different reachability. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairEscape
open R5KFairSimultaneous R5KFairAudit R5KFairAxioms R5KFairCompile R5KLogic R5KLowerGap
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic Function R5KWorlds
variable {F : Set Formula} {B : Body} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {w u : World} {i L m : ℕ} {s : Site} {p : Formula} {τ : ℕ → Obj}
  {α : Type} {a c : α} {Γ : List (N α)} {σ : α → Obj} {r : List Bool}

theorem address (d : Tree F a c Γ) (h : History B o ρ Q i L u s τ d r σ w) :
    ∃ l, s.1.reverse = r.reverse ++ l := by
  induction d generalizing r w with
  | ident | refl | subst | good | test => simp [History] at h
  | source => rw [History] at h; rw [h.2.1]; exact ⟨[],by simp⟩
  | weak _ _ ih => rw [History] at h; exact ih h.2
  | both _ _ ih jh | cut _ _ _ ih jh =>
    rw [History] at h
    obtain ⟨_,_,_,t|t⟩ := h
    · obtain ⟨l,e⟩ := ih t.2; exact ⟨false::l,by simpa using e⟩
    obtain ⟨l,e⟩ := jh t.2; exact ⟨true::l,by simpa using e⟩
  | left _ ih | right _ ih | ex _ _ ih =>
    rw [History] at h; obtain ⟨_,_,_,_,t⟩ := h; exact ih t
  | all _ ih => rw [History] at h; obtain ⟨_,_,_,_,_,_,t⟩ := h; exact ih t

def closedSide (d : Tree F false true [goal Q]) (j : p ∈ F) (b : Source.Base p) :
    Tree F false true [goal Q] :=
  .cut (.atom true true false false)
    (.cut (tr (fun _ => false) true p)
      (.weak (by simp) (.source p j b ⟨fun _ => false,rfl⟩))
      (.weak (by simp) (.refl false)))
    (.weak (fun _ h => .tail _ h) d)

def copies (d : Tree F false true [goal Q]) (j : p ∈ F) (b : Source.Base p) :=
  graft (closedSide d j b) j b (fun _ => false)

def live (p : Formula) : Site := ([false],p)
def dead (p : Formula) : Site := ([false,false,true],p)

variable {d : Tree F false true [goal Q]} {j : p ∈ F} {b : Source.Base p}

theorem both_in (d : Tree F false true [goal Q]) (j : p ∈ F) (b : Source.Base p) :
    live p ∈ sites (copies d j b) [] ∧ dead p ∈ sites (copies d j b) [] := by
  simp [copies,graft,closedSide,sites,dead,live]

theorem dropWeak {Δ : List (N α)} {k : Γ ⊆ Δ} {e : Tree F a c Γ}
    (h : History B o ρ Q i L u s τ (.weak k e) r σ w) : History B o ρ Q i L u s τ e r σ w := by
  rw [History] at h; exact h.2

theorem blocked : ¬Hit B o ρ Q (copies d j b) i L m w (dead p) := by
  rintro ⟨_,_,_,_,_,_,_,_,_,h⟩
  rw [copies,graft,History] at h
  obtain ⟨_,_,_,a|a⟩ := h
  · obtain ⟨l,e⟩ := address _ a.2; simp [dead] at e
  have h := dropWeak a.2
  rw [closedSide,History] at h
  obtain ⟨_,_,_,z|z⟩ := h
  · have k := z.1.1.no _ List.mem_cons_self
    rw [N.map] at k
    exact noRefl z.1.1.lose z.1.2 k
  obtain ⟨l,e⟩ := address _ z.2; simp [dead] at e

theorem reachable (j : p ∈ F) (b : Source.Base p) (ht : (copies d j b).height+1 < m)
    (cap : (goal Q).depth ≤ L) (len : size p ≤ L) (res : Residual p)
    (z : Core B o ρ Q i L w) (pay : Pay w (bank L (fuel L m)))
    (root : No B o ρ w ((goal Q).map initial)) (neg : Negative B o ρ w p) :
    OnSite B o ρ Q (copies d j b) i L w (live p) allZero := by
  have st : State B o ρ Q i L w initial false true [goal Q] := by
    refine ⟨z,(fun _ _ a => by cases a),rfl,rfl,?_,?_⟩
    · intro A h; obtain rfl := List.mem_singleton.mp h; exact cap
    intro A h; obtain rfl := List.mem_singleton.mp h; exact root
  let A := tr (fun _ => false) true p
  have sz : A.depth ≤ L := (R5KFairInduction.depth_eq ..).trans_le len
  have u : State B o ρ Q i L w initial false true [A,goal Q] :=
    st.cons sz (by unfold A; rw [tr_map]; exact neg)
  have l := u.sub (Δ := [A]) (by simp)
  have fee : Pay w (bank L (L+1)) := pay.lower (by unfold bank fuel; omega)
  have trc := track (B := B) (tr id true p) z.lose fee len (Nat.lt_succ_of_le len)
    (zero_ready w) (by rw [tr_map,comp_id]; exact neg)
  rw [tr_map,comp_id] at trc
  refine ⟨(both_in d j b).1,⟨j,b,res,len,zero_ready _,rfl⟩,
    ⟨z,fee,.source p j b _ (zero_ready _) ,neg,trc⟩,
    ⟨st,pay.lower (by unfold bank fuel; omega)⟩,?_⟩
  rw [copies,graft,History]
  simp only [copies,graft,Tree.height] at ht
  refine ⟨_,_,still z.lose (pay.lower ?_),.inl ?_⟩
  · simp only [Tree.height]; unfold bank fuel; omega
  rw [fixed_initial,History,History]
  refine ⟨⟨u,pay.lower ?_⟩,⟨l,pay.lower ?_⟩,rfl,rfl,(fun _ => false),rfl,rfl⟩ <;>
    simp only [Tree.height] <;> unfold bank fuel <;> omega

inductive Known : Body → Formula → Prop where
  | single : Known body oneReq
  | loop : Known body loopReq
  | double : Known family twoReq

theorem Known.base (h : Known B p) : Source.Base p := by
  cases h
  · exact single_source
  · exact R5KFairInduction.legal
  · exact R5KFairFamilies.double_source

theorem Known.example (h : Known B p) (a : Examples o ρ w) (l : Lose o ρ w)
    (pay : Pay w (bank L (L+1))) (len : 10 ≤ L) :
    size p ≤ L ∧ Residual p ∧ Negative B o ρ w p := by
  obtain ⟨x,y,z,_⟩ := separated a l pay len
  cases h
  · exact ⟨(Nat.le_succ 9).trans len,classify single_source (zero_ready _) x,a.single⟩
  · exact ⟨(show 5 ≤ 10 by decide).trans len,
      classify R5KFairInduction.legal (zero_ready _) y,a.loop⟩
  exact ⟨len,.collect R5KFairFamilies.double_mat R5KFairFamilies.double_fresh
    (fun j => (inclusion j).excluded (zero_ready w) z),a.double⟩

/-- Both addresses occur on the modified root tree. A paid negative example
hits the first infinitely often, whereas no body can ever hit the other. -/
theorem contrast (runs : Runs o Q i) (d : Tree F false true [goal Q]) (j : p ∈ F) (h : Known B p) :
    let e := copies d j h.base
    live p ∈ sites e [] ∧ dead p ∈ sites e [] ∧
    (∀ C o' ρ i' L m w, ¬Hit C o' ρ Q e i' L m w (dead p)) ∧
    ∀ M, ∃ L ≥ M, ∃ (a v : D) (l : a < v), v < R5KLowerRestart.FairRun.graph.a ∧
      Edge (bank L (fuel L e.budget + 9)) a.val v.val ∧
      ∃ w, Started o Q i L (fuel L e.budget) (R5KFairAudit.single i a v l) w ∧
        Examples o (rank Q) w ∧ OnSite B o (rank Q) Q e i L w (live p) allZero ∧
        Hit B o (rank Q) Q e i L e.budget w (live p) := by
  intro e
  refine ⟨(both_in d j h.base).1,(both_in d j h.base).2,fun _ _ _ _ _ _ _ => blocked,?_⟩
  classical
  intro M
  obtain ⟨_,_,_,r⟩ := recurrent_pair runs e.bounds.2.1 e.bounds.2.2 {body,family} (by simp) (by simp)
  obtain ⟨L,b,big,budget,a,v,l,small,edge,w,start,_,ex,_,_,_,_,_,_,old,new⟩ := r M
  have pay := paid start
  obtain ⟨len,res,neg⟩ := h.example ex old.obs.1.lose (pay.lower (by unfold bank fuel; omega)) big
  have root : No B o (rank Q) w ((goal Q).map initial) := by
    cases h
    · exact old.root.1.no _ List.mem_cons_self
    · exact old.root.1.no _ List.mem_cons_self
    exact new.root.1.no _ List.mem_cons_self
  have live' := reachable j h.base e.bounds.2.1 (by unfold width at budget; omega) len res
    (switch B old.obs.1) pay root neg
  exact ⟨L,b,a,v,l,small,edge,w,start,ex,live',live'.hit pay⟩
end R5KFairEscape
