import R5TranslateImpFuel

/-! 在同一 G 的上下文中放入五种程序图。相同关系可以共用同一实际槽，
    无需任意两个程序的索引不同。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5TranslateImp
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second BoundedDef Parse Truth Function
open R5AdmissibleModel R5AdmissibleSemantics R5UpperKB R5UpperTranslation R5TranslateEnd
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
  (F : R5UpperTruth.Frame L) (k : ℕ) (d e : N L)

def Displays (a : L.M) (p : N L → N L → Prop) :=
  ∀ x y : N L, Graph.Entry (inL V) a.val x.val y.val ↔ p x y

include F in
theorem run_graph : ∃ a : L.M, Displays a (runs k e) := by
  obtain ⟨a,h⟩ := F.graph_edge k (K L).zero e
  refine ⟨a,fun x y => (h x y).trans ?_⟩
  exact ⟨fun t => t.2.2, fun t => ⟨.inl rfl,.inl rfl,t⟩⟩

include F in
theorem symbol_graph (i : ℕ) : ∃ a : L.M, Displays a (E L i) := by
  obtain ⟨a,h⟩ := F.symbol i
  exact ⟨a,fun x y => ((R5UpperTruth.window L F.Z).entry a (F.num x) (F.num y)).symm.trans (h _ _)⟩

include F in
theorem tables : ∃ a : ℕ → L.M, ∀ i, Displays (a (min i 4)) (tests k d e i) := by
  obtain ⟨D,m⟩ := run_graph F k d
  obtain ⟨E,r⟩ := run_graph F k e
  obtain ⟨l,y⟩ := symbol_graph F Raw.fstIndex
  obtain ⟨v,w⟩ := symbol_graph F Raw.sndIndex
  obtain ⟨s,t⟩ := symbol_graph F Raw.succIndex
  refine ⟨symbols D E l v s,?_⟩
  intro i
  match i with
  | 0 => exact m
  | 1 => exact r
  | 2 => exact y
  | 3 => exact w
  | i+4 => rw [min_eq_right (by omega : 4 ≤ i+4)]; exact t

variable {F} {G : L.M} (J : F.Context G)

def Shared (u : ℕ → N L → N L → Prop) :=
  ∀ i j, u i = u j → J.σ (port i) = J.σ (port j)

theorem clip (i : ℕ) : tests k d e (min i 4) = tests k d e i := by
  match i with
  | 0 | 1 | 2 | 3 => rfl
  | i+4 => rw [min_eq_right (by omega : 4 ≤ i+4)]; rfl

def Stored (v : Obj V) (p : N L → N L → Prop) (r : Obj V × L.M) :=
  Graph.Entry (inL V) v r.1 r.2.val ∧ Displays r.2 p

/-- 也可使用预先备好的公共参数列。只改名称 8 及以上，不改前八项或赋值本身。 -/
theorem install (has : ∀ i, ∃ r, Stored J.v (tests k d e i) r) :
    ∃ K : F.Context G, K.v=J.v ∧ K.n=J.n ∧ K.l=J.l ∧ K.r=J.r ∧ K.R=J.R ∧
      (∀ i, i<8 → K.σ i=J.σ i) ∧ Graphs K (tests k d e) ∧ Shared K (tests k d e) := by
  let pick (i : ℕ) := Classical.choose (has i)
  have eq (i j) (a : tests k d e i = tests k d e j) : pick i = pick j := by
    let X := {p : N L → N L → Prop // ∃ r, Stored J.v p r}
    let get := fun p : X => Classical.choose p.property
    exact congrArg get (show (⟨_,has i⟩ : X) = ⟨_,has j⟩ from Subtype.ext a)
  let σ := fun i => if i<8 then J.σ i else (pick (i-8)).1
  let ρ := fun i => if i<8 then J.ρ i else R5TruthArithmetic.emb F (pick (i-8)).2
  have fit : Truth.Match (inL V) F.c J.v σ ρ := by
    intro i
    unfold σ ρ
    split
    · exact J.fit i
    exact (Classical.choose_spec (has _)).1
  let K : F.Context G := ⟨J.l,J.r,J.R,J.proj,J.display,J.v,J.n,σ,ρ,J.mv,J.len,J.fin,
    fun i => J.len.domain (fit i),fit,J.numbers,J.reals,J.first,J.second,J.edge,J.rel,J.families,J.fixed⟩
  refine ⟨K,rfl,rfl,rfl,rfl,rfl,fun i a => if_pos a,?_,?_⟩
  · intro i
    change ∀ x y : N L, Graph.Entry (inL V) (ρ (port i)).val x.val y.val ↔ _
    simp only [ρ,port,if_neg (by omega : ¬8 + min i 4 < 8),Nat.add_sub_cancel_left]
    rw [eq _ _ (clip k d e i)]
    exact (Classical.choose_spec (has i)).2
  intro i j a
  change σ (port i) = σ (port j)
  simp only [σ,port,if_neg (by omega : ¬8 + min i 4 < 8),if_neg (by omega : ¬8 + min j 4 < 8),
    Nat.add_sub_cancel_left,eq _ _ (clip k d e i),eq _ _ (clip k d e j),eq _ _ a]

/-- 逐项追加到原赋值。 -/
theorem extend (a : ℕ → L.M) (r : ℕ) : ∃ K : F.Context G,
    Sub (inL V) J.v K.v ∧ K.σ=J.σ ∧ K.l=J.l ∧ K.r=J.r ∧ K.R=J.R ∧
      ∀ i, i<r → ∃ j, Graph.Entry (inL V) K.v j (a i).val := by
  induction r with
  | zero => exact ⟨J,fun _ h => h,rfl,rfl,rfl,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ r ih =>
    obtain ⟨K,sub,s,l,b,t,g⟩ := ih
    obtain ⟨w,m,ap⟩ := F.row.1.2.2 _ K.mv _ (F.inside (a r))
    obtain ⟨n,sn,fn⟩ := kp_finite_succ L.H.innerCore K.fin
    have len := kp_push_length L.H.innerCore F.row m K.len sn ap
    let W : F.Context G := ⟨K.l,K.r,K.R,K.proj,K.display,w,n,K.σ,K.ρ,m,len,fn,
      fun i => (sn _).mpr (.inl (K.slots i)),fun i => (app_sub ap).move (K.fit i),
      K.numbers,K.reals,K.first,K.second,K.edge,K.rel,K.families,K.fixed⟩
    refine ⟨W,fun _ h => app_sub ap _ (sub _ h),s,l,b,t,?_⟩
    intro i h
    by_cases eq : i=r
    · subst i
      exact ⟨K.n,(ap.kp_entry L.H.innerCore K.len).mpr (.inr ⟨rfl,rfl⟩)⟩
    obtain ⟨j,mj⟩ := g i (by omega)
    exact ⟨j,(app_sub ap).move mj⟩

/-- 对任意旧 J 扩展一次。后续原译本、End、证明带和真值都取同一个 K。 -/
theorem prepare : ∃ K : F.Context G, Sub (inL V) J.v K.v ∧ K.l=J.l ∧ K.r=J.r ∧ K.R=J.R ∧
    (∀ i, i<8 → K.σ i=J.σ i) ∧ Graphs K (tests k d e) ∧ Shared K (tests k d e) := by
  obtain ⟨a,u⟩ := tables F k d e
  obtain ⟨W,sub,s,l,b,t,g⟩ := extend J a 5
  have has (i) : ∃ r, Stored W.v (tests k d e i) r := by
    obtain ⟨j,m⟩ := g (min i 4) (by omega)
    exact ⟨⟨j,_⟩,m,u i⟩
  obtain ⟨K,v,_,l',b',t',s',h,c⟩ := install k d e W has
  exact ⟨K,by rwa [v],l'.trans l,b'.trans b,t'.trans t,fun i m => (s' i m).trans
    (congrFun s i),h,c⟩

end
end R5TranslateImp
