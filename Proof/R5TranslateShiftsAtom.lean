import R5TranslateShiftsFormula
import R5TranslateImp
import R5TranslateSymbolsAlias

/-! 两边的关系原子用同一个集合公式展开。固定程序槽来自插入点下方，外壳的
    局部量词则和原式的量词一样在两边同步追加。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5TranslateShifts
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function Parse Truth R5TruthScheme
open R5TranslatePool R5AdmissibleModel
open R5UpperTruth (Build)
noncomputable section
variable {U : Type} {V : Relation U} {n m h f g i j : U}

structure Lift (V : Relation U) (h n m : U) : Prop where
  sub : Sub V h n
  succ : Check.Succ V n m

theorem Lift.slot (H : Core V) (e : Lift V h n m) : Slot V h n m :=
  .inr ⟨fun a => H.kp.asymmetric (e.sub _ a) (e.sub _ a),e.succ⟩

theorem Lift.more (H : Core V) (e : Lift V h n m) (s : Check.Succ V n i) (t : Check.Succ V m j) :
    Lift V h i j := by
  obtain rfl : m=i := H.kp.same_succ e.succ s
  exact ⟨fun _ a => (s _).mpr (.inl (e.sub _ a)),t⟩

variable [Nonempty U] {p : Formula} {σ τ : ℕ → U}
theorem build (H : Core V) (l : Lift V h n m) (fn : FiniteOrd V n) (fm : FiniteOrd V m)
    (a : ∀k, Mem V (σ k) n) (b : ∀k, Mem V (τ k) m) (c : ∀k, Slot V h (σ k) (τ k))
    (v : Build V n σ p f) (w : Build V m τ p g) : Built V h n m f g := by
  induction v generalizing m τ g with
  | eq t q =>
    cases w with
    | eq u r => exact Built.atom H fn fm (a _) (a _) (b _) (b _) (c _) (c _) q r (.inl ⟨t,u⟩)
  | mem t q =>
    cases w with
    | mem u r => exact Built.atom H fn fm (a _) (a _) (b _) (b _) (c _) (c _) q r (.inr ⟨t,u⟩)
  | neg t _ ih =>
    cases w with
    | neg u y => exact Built.neg H (ih l fn fm a b c y) t u
  | both t q _ _ ih jh =>
    cases w with
    | both u r y z => exact Built.conj H (ih l fn fm a b c y) (jh l fn fm a b c z) t u q r
  | @ex n σ i p x f j t s _ ih =>
    cases w with
    | ex u r y =>
      refine Built.ex H (ih (l.more H s r) (succ_fin H fn s) (succ_fin H fm r)
        (R5UpperTruth.next_slots s a i) (R5UpperTruth.next_slots r b i) ?_ y) fn fm t u s r (l.slot H)
      intro k
      by_cases e : k=i
      · subst k; simp only [update_self]; exact l.slot H
      simp only [update_of_ne e]; exact c k

/-- 关系号固定后，每个名称只可取第一实参、第二实参或前缀中一个固定槽。 -/
def Templates (D : AtomRule V) (base : U) := ∀ a, ∃ (p : Formula) (θ : U → U → ℕ → U),
  (∀k, (∀i j, θ i j k=i) ∨ (∀i j, θ i j k=j) ∨ ∃v, Mem V v base ∧ ∀i j, θ i j k=v) ∧
  ∀ n i j f, D.read n a i j f → Build V n (θ i j) p f

variable {D : AtomRule V} {base a k z : U}
theorem Templates.atom (H : Core V) (t : Templates D base) (u : Sub V base h) (l : Lift V h n m)
    (fn : FiniteOrd V n) (fm : FiniteOrd V m) (mi : Mem V i n) (mj : Mem V j n)
    (mk : Mem V k m) (mz : Mem V z m) (ci : Slot V h i k) (cj : Slot V h j z)
    (v : D.read n a i j f) (w : D.read m a k z g) : Built V h n m f g := by
  obtain ⟨p,θ,r,b⟩ := t a
  have q (y) : Mem V (θ i j y) n ∧ Mem V (θ k z y) m ∧ Slot V h (θ i j y) (θ k z y) := by
    rcases r y with e|e|⟨d,md,e⟩ <;> rw [e,e]
    · exact ⟨mi,mk,ci⟩
    · exact ⟨mj,mz,cj⟩
    have mh := u d md
    have mn := l.sub d mh
    exact ⟨mn,(l.succ _).mpr (.inl mn),.inl ⟨mh,rfl⟩⟩
  exact build H l fn fm (fun y => (q y).1) (fun y => (q y).2.1) (fun y => (q y).2.2)
    (b _ _ _ _ v) (b _ _ _ _ w)

open R5UpperTranslation R5UpperKB R5TranslateImp R5TranslateEnd
variable {L : Layer V} {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)} {d e : N L}

theorem catalogue_templates (c : R5TranslateSymbols.Compatible R J d e) :
    Templates ((catalogue J).rule (env R d e)) J.n := by
  intro a
  by_cases hit : ∃k, a=(env R d e k).val
  · obtain ⟨k,rfl⟩ := hit
    refine ⟨relation k,args J.σ k,?_,?_⟩
    · intro t
      match t with
      | 0 => exact .inl fun _ _ => rfl
      | 1 => exact .inr (.inl fun _ _ => rfl)
      | 2 => exact .inr (.inr ⟨_,J.slots (domain k),fun _ _ => rfl⟩)
      | _+3 => exact .inr (.inr ⟨_,J.slots (port (k-5)),fun _ _ => rfl⟩)
    rintro _ _ _ _ ⟨j,_,eq,_,b⟩
    obtain ⟨r,s⟩ := c k j (Subtype.ext eq)
    rw [r,s]; exact b
  refine ⟨.eq 0 1,fun i _ _ => i,fun _ => .inl fun _ _ => rfl,?_⟩
  rintro _ _ _ _ ⟨k,_,eq,_⟩
  exact (hit ⟨k,eq⟩).elim

end
end R5TranslateShifts
