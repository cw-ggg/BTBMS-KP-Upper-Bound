import R5KFairEscapeStep

/-! Finite simultaneous saturation at one real starting world. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairEscape
open R5KFairSimultaneous R5KFairAudit R5KFairAxioms R5KFairCompile R5KLogic R5KLowerGap
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic Function R5KWorlds
open R5KLowerRestart.FairRun (graph)
open scoped Classical
variable {F : Set Formula} {B : Body} {o : OrderD} {Q : Declared.Order}
  {w u v x : World} {i L U m n : ℕ} {s : Site} {d : Tree F false true [goal Q]} {β : Type*}

abbrev Query := Body → Site → (ℕ → Obj) → Prop

def Stable (P : Query) := ∀ B s τ w v q f, Keep w v q f → Ready w τ → P B s τ → P B s (shift f ∘ τ)

def Seen (o : OrderD) (ρ : Valuation) (Q : Declared.Order) (d : Tree F false true [goal Q])
    (i L m : ℕ) (w : World) (P : Query) :=
  ∃ B s u τ, P B s τ ∧ s ∈ sites d [] ∧ Data F L u (tr τ true s.2) s τ ∧
    Observed B o ρ Q F i L u (tr τ true s.2) ∧
    ∃ v f, Step o ρ w v L (L+1+m) f ∧ Visit B o ρ Q i L d initial v ∧
      History B o ρ Q i L u s τ d [] initial v

def Here (o : OrderD) (ρ : Valuation) (Q : Declared.Order) (d : Tree F false true [goal Q])
    (i L : ℕ) (w : World) (P : Query) :=
  ∃ B s τ, P B s τ ∧ OnSite B o ρ Q d i L w s τ

def Saturated (o : OrderD) (ρ : Valuation) (Q : Declared.Order) (d : Tree F false true [goal Q])
    (i L m : ℕ) (w : World) (T : Finset β) (P : β → Query) :=
  ∀ t ∈ T, Seen o ρ Q d i L m w (P t) → Here o ρ Q d i L w (P t)

/-- One change of starting world costs at most this many width units. -/
def charge (m : ℕ) := (m+11)/3

theorem charge_ok (h : L + charge m ≤ U) : reserve L m ≤ bank U (U+1) := by
  unfold reserve bank fuel; unfold charge at h; omega

theorem saturateFrom {ρ : Valuation} (init : ℕ → World → Prop) (a : init U w)
    (carry : ∀ {U L w v g}, init U w → reserve L m ≤ bank U (U+1) → n ≤ L →
      Lose o ρ v → Pay v (bank U (U+1)) → Keep w v (reserve L m) g → init L v)
    (ht : d.height+1 < m) (cuts : d.cuts < m) (bud : width Q m ≤ n)
    (T : Finset β) (P : β → Query) (stable : ∀ t ∈ T, Stable (P t))
    (room : n + T.card * charge m ≤ U) :
    ∃ L, n ≤ L ∧ L ≤ U ∧ ∃ u, init L u ∧
      Saturated o ρ Q d i L m u T P := by
  let ok := fun S : Finset β => ∃ L, n + T.card * charge m ≤ L + S.card * charge m ∧
    L ≤ U ∧ ∃ u, init L u ∧ ∀ t ∈ S, Here o ρ Q d i L u (P t)
  have ne : (T.powerset.filter ok).Nonempty := by
    refine ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),U,
      by simpa using room,le_rfl,w,a,by simp⟩⟩
  obtain ⟨S,j,best⟩ := Finset.exists_max_image _ Finset.card ne
  obtain ⟨sub,L,b,le,u,start,all⟩ := Finset.mem_filter.mp j
  have sub' := Finset.mem_powerset.mp sub
  have cm := Nat.mul_le_mul_right (charge m) (Finset.card_le_card sub')
  refine ⟨L,by omega,le,u,start,?_⟩
  rintro t mem ⟨B,s,v,τ,test,site,data,obs,b',f,step,z,path⟩
  by_cases e : t ∈ S
  · exact all t e
  have ins : insert t S ⊆ T := Finset.insert_subset mem sub'
  have card := Finset.card_insert_of_notMem e
  have lt := Nat.mul_le_mul_right (charge m) (Finset.card_le_card ins)
  rw [card,Nat.succ_mul] at lt
  let V := L - charge m
  have low : n ≤ V := by unfold V; omega
  have r := charge_ok (m := m) (L := V) (U := L) (by unfold V; omega)
  obtain ⟨g,k,a'⟩ := absorb site data obs step z path ht cuts (bud.trans low) r
  have next := carry start r low obs.1.lose obs.2.1 k
  exfalso
  apply (Nat.not_succ_le_self S.card)
  rw [Nat.succ_eq_add_one,← card]
  apply best _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ins,?_⟩)
  refine ⟨V,by rw [card,Nat.succ_mul]; unfold V; omega,by unfold V; omega,v,next,?_⟩
  intro t' j'
  rcases Finset.mem_insert.mp j' with rfl|l
  · exact ⟨B,s,τ,test,a'⟩
  obtain ⟨C,s',σ,p,y⟩ := all t' l
  exact ⟨C,s',_,stable t' (sub' l) _ _ _ _ _ _ _ k y.data.ready p,
    y.transfer ht cuts (bud.trans low) (obs.2.1.lower (le_trans (by unfold reserve bank; omega) r)) obs.1.lose r k⟩

variable {T : Finset β} {P : β → Query}

theorem saturate (a : Started o Q i U (fuel U m) x w)
    (ht : d.height+1 < m) (cuts : d.cuts < m) (bud : width Q m ≤ n)
    (T : Finset β) (P : β → Query) (stable : ∀ t ∈ T, Stable (P t))
    (room : n + T.card * charge m ≤ U) :
    ∃ L, n ≤ L ∧ L ≤ U ∧ ∃ u, Started o Q i L (fuel L m) x u ∧
      Saturated o (rank Q) Q d i L m u T P := by
  exact saturateFrom (fun L w => Started o Q i L (fuel L m) x w) a
    (fun b r low => reset b r (by unfold width at bud; omega)) ht cuts bud T P stable room

theorem saturate_runs (runs : Runs o Q i) (ht : d.height+1 < m) (cuts : d.cuts < m)
    (bud : width Q m ≤ n) (T : Finset β) (P : β → Query) (stable : ∀ t ∈ T, Stable (P t))
    {p v : D} (l : p < v) (small : v < graph.a) (e : Edge (bank U (fuel U m + 9)) p.val v.val)
    (room : n + T.card * charge m ≤ U) :
    ∃ L, n ≤ L ∧ L ≤ U ∧ Edge (bank L (fuel L m + 9)) p.val v.val ∧
      ∃ u, Started o Q i L (fuel L m) (R5KFairAudit.single i p v l) u ∧
        Joint o (rank Q) Q d i L m u ∧ Saturated o (rank Q) Q d i L m u T P := by
  obtain ⟨_,a,_⟩ := runs d ht cuts (bud.trans (by omega : n ≤ U)) p v l small e
  obtain ⟨L,b,h,u,start,sat⟩ := saturate a ht cuts bud T P stable room
  exact ⟨L,b,h,lower e (by unfold bank fuel; omega),u,start,
    started_joint d ht cuts (bud.trans b) start,sat⟩
end R5KFairEscape
