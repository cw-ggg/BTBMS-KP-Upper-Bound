import R5KFairSimultaneousLocal

/-! Each four additional payments can repair a single outstanding row.
Previously covered rows are transported rather than re-selected. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairSimultaneous
open R5KFairAudit R5KFairAxioms R5KFairCompile R5KLogic R5KLowerGap Function
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic
open OmegaY.PTO.Gap.Thin GapStudy.Separation OneY.PairPTO OneY.PairPTO.ACA Val.Bounded
open R5KLowerRestart.FairRun (X)
open scoped Classical
variable {o : OrderD} {ρ : Valuation} {w u v : World} {L k q : ℕ} {f g : X → X}
  {p : Formula} {τ : ℕ → Obj} {x y z : Obj}

theorem chain (a : Keep w u q f) {r : ℕ} (b : Keep u v r g) (l : q ≤ r) : Keep w v q (g ∘ f) where
  mem j := b.mem (whole (a.mem j))
  mono j h e := b.mono (whole (a.mem j)) (whole (a.mem h)) (a.mono j h e)
  left j := (b.left (whole (a.mem j))).trans (a.left j)
  nums := a.nums.trans b.nums
  reg := a.reg.trans b.reg
  inside j h d e := b.inside (whole (a.mem j)) (whole (a.mem h)) (d.trans a.reg) (a.inside j h d e)
  terminal j d t e := b.terminal (a.mem (whole j)) (d.trans a.reg) (t.trans_le l) (a.terminal j d t e)

theorem reduceKeep {r : ℕ} (a : Keep w u q f) (l : r ≤ q) : Keep w u r f :=
  ⟨a.toPlace,fun j d t => a.terminal j d (t.trans_le l)⟩

theorem upd (a : Ready w τ) (i : ℕ) (b : Avail w x) : Ready w (update τ i x) := by
  intro j; by_cases e : j = i
  · simpa [e] using b
  rw [update_of_ne e]; exact a j

theorem shiftSat (a : Ready w τ) (m : Matrix true p) (t : Keep w v q f) (h : Sat τ p) :
    Sat (shift f ∘ τ) p := by
  have k : N.Holds rel τ (tr id true p) := by rw [tr_small_real m,comp_id]; exact h
  have j := carried a t (tr_small m id true) k
  rw [tr_small_real m,comp_id] at j; exact j

def Solved (τ : ℕ → Obj) (p : Formula) (x y : Obj) := Sat (update (update τ 0 x) 1 y) p

theorem witness (a : Ready w τ) (m : Matrix true p) (b : member x (τ 2))
    (h : Trace body o ρ L (k+4) w (tr τ true (Schema.collect p))) :
    ∃ v f y, Keep w v (bank L 0) f ∧ Lose o ρ v ∧ Pay v (bank L k) ∧ Avail v y ∧
      Solved (shift f ∘ τ) p (shift f x) y := by
  rw [Schema.collect,Formula.imp,tr,tr,Bool.not_true,Trace] at h
  obtain ⟨v₁,g₁,t₁,d₁⟩ := h _ (.inl rfl)
  rw [tr_map,Formula.all,tr,tr,Bool.not_false,tr,Bool.not_true,Trace] at d₁
  have ax := down (a 2) b
  obtain ⟨v₂,g₂,t₂,d₂⟩ := d₁ _ (available t₁.toKeep ax)
  rw [tr_inst,tr_map,comp_update,Formula.imp,tr,tr,Bool.not_false,Trace] at d₂
  obtain ⟨v₃,g₃,t₃,d₃|d₃⟩ := d₂
  · rw [tr_map] at d₃
    have r := (stable t₁.toKeep ax (a 2)).mpr b
    have r' := (stable t₂.toKeep (available t₁.toKeep ax) (available t₁.toKeep (a 2))).mpr r
    have r'' := (stable t₃.toKeep (available t₂.toKeep (available t₁.toKeep ax))
      (available t₂.toKeep (available t₁.toKeep (a 2)))).mpr r'
    apply False.elim
    apply plain _ (Matrix.mem 0 2) _ d₃
    · exact shift_ready (upd (shift_ready (shift_ready a t₁.toKeep) t₂.toKeep) _
        (available t₂.toKeep (available t₁.toKeep ax))) t₃.toKeep
    simpa [Sat,bel,Formula.Real,rel] using r''
  rw [tr_map,comp_update,tr,tr,Bool.not_true,Trace] at d₃
  obtain ⟨v₄,g₄,y,t₄,ay,d₄⟩ := d₃
  rw [tr_map,← show ∀ σ, lift (shift g₄ ∘ σ) 1 = Option.map (shift g₄) ∘ lift σ 1 from by
    intro σ; funext j; by_cases e : j = 1 <;> simp [lift,e],tr_inst,comp_update] at d₄
  have r₁ : Keep w v₁ (bank L 0) g₁ := reduceKeep t₁.toKeep (by unfold bank; omega)
  have r₂ := chain r₁ t₂.toKeep (by unfold bank; omega)
  have r₃ := chain r₂ t₃.toKeep (by unfold bank; omega)
  have r₄ := chain r₃ t₄.toKeep (by unfold bank; omega)
  refine ⟨_,_,y,r₄,t₄.lose,t₄.paid,ay,?_⟩
  have ready := upd (upd (shift_ready a r₄) 0 (available r₄ ax)) 1 ay
  simp only [← shift_comp,comp_assoc,comp_apply] at ready ⊢
  by_contra neg
  exact plain ready (Matrix.neg m) neg d₄

def Except (τ : ℕ → Obj) (p : Formula) (z : Obj) (S : Finset Obj) :=
  ∀ x, member x (τ 2) → x ∉ S → ∃ y, member y z ∧ Solved τ p x y

variable {S : Finset Obj}

theorem Except.move (e : Except τ p z S) (a : Ready w τ) (az : Avail w z)
    (m : Matrix true p) (t : Keep w v q f) :
    Except (shift f ∘ τ) p (shift f z) (S.image (shift f)) := by
  intro b j h
  obtain ⟨x,l,rfl⟩ := back t (a 2) j
  obtain ⟨y,g,k⟩ := e x l (fun r => h (Finset.mem_image_of_mem _ r))
  have ay := down az g
  refine ⟨_,(stable t ay az).mpr g,?_⟩
  have d := shiftSat (upd (upd a 0 (down (a 2) l)) 1 ay) m t k
  rw [comp_update,comp_update] at d; exact d

theorem Except.repair (e : Except τ p z (insert x S)) (az : Avail w z)
    (ay : Avail w y) (s : Solved τ p x y) : ∃ t, Avail w t ∧ Except τ p t S := by
  have t : Tame (insert y (col z)) := by
    constructor
    · exact ((columns z).off.insert y).subset (by intro b h; rcases h with ⟨rfl|j,l⟩; exact .inl rfl; exact .inr ⟨j,l⟩)
    rcases (columns z).cases with l|l
    · exact .inl (l.insert y)
    exact .inr (l.subset (fun _ h => ⟨h.1,fun k => h.2 (.inr k)⟩))
  obtain ⟨u,au,g⟩ := represent (w := w) t (fun _ h => by
    rcases h with rfl|j; exact ay; exact down az j)
  refine ⟨u,au,fun b j n => ?_⟩
  by_cases d : b = x
  · subst b; exact ⟨y,(g _).mpr (.inl rfl),s⟩
  obtain ⟨c,r,k⟩ := e _ j (fun l => (Finset.mem_insert.mp l).elim d n)
  exact ⟨c,(g _).mpr (.inr r),k⟩

theorem impossibleBound (a : Ready w τ) (az : Avail w z) (m : Matrix true p)
    (fresh : ¬p.free false 3) (e : Except τ p z ∅) (t : Trace body o ρ L k w (tr τ true (Schema.collect p))) : False := by
  cases k with
  | zero => simp [Trace] at t
  | succ k =>
    rw [Schema.collect,Formula.imp,tr,tr,Bool.not_true,Trace] at t
    obtain ⟨v,g,r,b⟩ := t _ (.inr rfl)
    rw [tr_map] at b
    have small := every_small (by decide : (0 : ℕ) ≠ 2) (Matrix.bd 1 3 (by decide) m)
    apply exists_plain (o := o) (ρ := ρ) (L := L) (k := k) (j := 3) (shift_ready a r.toKeep) small _ b
    refine ⟨_,available r.toKeep az,?_⟩
    simp (disch := decide) only [Sat,every_real,Thin.bounded,bel,Formula.Real,update_self,update_of_ne,
      update_comm (show (3 : ℕ) ≠ 0 by decide),update_comm (show (3 : ℕ) ≠ 1 by decide),
      Formula.real_update fresh]
    exact fun x j => e.move a az m r.toKeep _ j (by simp)

theorem track_source' (a : Ready w τ) (l : Lose o ρ w) (pay : Pay w (bank L k))
    (d : size p ≤ L) (b : size p < k) (h : No body o ρ w (tr τ true p)) :
    Trace body o ρ L k w (tr τ true p) := by
  have e : (tr id true p).map τ = tr τ true p := by rw [tr_map,comp_id]
  rw [← e] at h ⊢
  exact track _ l pay d b a h

theorem misses (n : ℕ) (m : Matrix true p) (fresh : ¬p.free false 3)
    (a : Ready w τ) (az : Avail w z) (l : Lose o ρ w) (pay : Pay w (bank L k))
    (d : size (Schema.collect p) ≤ L) (budget : size (Schema.collect p) + 4*n < k)
    (no : No body o ρ w (tr τ true (Schema.collect p))) (card : S.card ≤ n) :
    ¬Except τ p z S := by
  induction n generalizing w τ z k S with
  | zero =>
    have h : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst S
    intro e
    exact impossibleBound a az m fresh e (track_source' a l pay d (by omega) no)
  | succ n ih =>
    intro e
    by_cases j : S.Nonempty
    · obtain ⟨x,j⟩ := j
      have lt := Finset.card_erase_lt_of_mem j
      by_cases b : member x (τ 2)
      · obtain ⟨k,rfl⟩ : ∃ k', k = k'+4 := ⟨k-4,by omega⟩
        have t := track_source' a l pay d (by omega) no
        obtain ⟨v,f,y,r,loss,payment,ay,h⟩ := witness a m b t
        have g := e.move a az m r
        have eq : S.image (shift f) = insert (shift f x) ((S.erase x).image (shift f)) := by
          rw [← Finset.image_insert,Finset.insert_erase j]
        rw [eq] at g
        obtain ⟨z',az',ok⟩ := g.repair (available r az) ay h
        have cap : (tr τ true (Schema.collect p)).depth ≤ L := by
          unfold size at d
          rw [← N.depth_map τ,tr_map,comp_id] at d; exact d
        have moved := H.carry no r (cheap (by simpa only [depth,N.depth_dual] using cap) 0)
        rw [R5KFairCompile.move,N.map_dual,tr_map] at moved
        exact ih (shift_ready a r) az' loss payment (by omega) moved
          (Finset.card_image_le.trans (by omega)) ok
      apply ih a az l pay (by omega) no (S := S.erase x) (by omega)
      intro u ju h
      exact e u ju (fun i => h (Finset.mem_erase.mpr ⟨by intro eq; exact b (eq ▸ ju),i⟩))
    rw [Finset.not_nonempty_iff_eq_empty.mp j] at e
    exact impossibleBound a az m fresh e (track_source' a l pay d (by omega) no)

def Many (w : World) (τ : ℕ → Obj) (p : Formula) (L : ℕ) :=
  ∀ z, Avail w z → ∀ S : Finset Obj, 3*size (Schema.collect p) + 4*S.card ≤ 3*L →
    ∃ x, member x (τ 2) ∧ x ∉ S ∧ ∀ y, member y z → ¬Solved τ p x y

theorem many (m : Matrix true p) (fresh : ¬p.free false 3)
    (a : Ready w τ) (l : Lose o ρ w) (pay : Pay w (bank L (L+1)))
    (no : No body o ρ w (tr τ true (Schema.collect p))) : Many w τ p L := by
  intro z az S b
  let d := size (Schema.collect p)
  have pay' : Pay w (bank d (d+4*S.card+1)) := pay.lower (by unfold bank d; omega)
  have h := misses S.card m fresh a az l pay' le_rfl (Nat.lt_succ_self _) no (S := S) le_rfl
  unfold Except at h
  push Not at h
  exact h

theorem Many.nonNumerical (h : Many w τ p L) (S : Finset Obj)
    (b : 3*size (Schema.collect p) + 4*S.card ≤ 3*L) :
    ∃ x, member x (τ 2) ∧ x ∉ S ∧ ∀ n, ¬Solved τ p x (num n) := by
  obtain ⟨x,r,t,k⟩ := h (atom 0) (by simp [Avail,atom]) S b
  exact ⟨x,r,t,fun n => k _ ((omega_iff _).mpr ⟨n,rfl⟩)⟩

variable {F : Set Formula} {Q : Declared.Order} {d : Tree F false true [goal Q]}
  {i n : ℕ} {s : Site}

theorem Hit.many (h : Hit body o ρ Q d i L n w s) (e : s.2 = Schema.collect p)
    (m : Matrix true p) (fresh : ¬p.free false 3) :
    ∃ u τ, Data F L u (tr τ true s.2) s τ ∧ Observed body o ρ Q F i L u (tr τ true s.2) ∧
      Many u τ p L ∧ ∃ v f, Step o ρ w v L (L+1+n) f ∧ Visit body o ρ Q i L d initial v ∧
        History body o ρ Q i L u s τ d [] initial v := by
  obtain ⟨_,u,τ,j,t,r⟩ := h
  refine ⟨u,τ,j,t,?_,r⟩
  rw [e] at t
  exact R5KFairSimultaneous.many m fresh j.ready t.1.lose t.2.1 t.2.2.2.1
end R5KFairSimultaneous
