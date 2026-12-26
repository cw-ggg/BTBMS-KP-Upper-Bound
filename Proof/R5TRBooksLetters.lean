import R5TRBooksCompare
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRBooks
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback
noncomputable section
open R5TRPropagate R5WCode R5TRFibres
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {G : Ground M} (W : Window G) (F : M.F)
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} (f : Frame path R) (facts : Facts M) {X : Type} {Γ : Ctx M X}
variable (w : HasW G) (L H : M.F) (P : Axis M) (α : M.R)
local notation "C" => compare W f L
local notation "D" => book W F f C H P w α

theorem memHead (c : Chart G (axis W) (Update f) F) {x b : M.R} {i : M.N}
    (h : M.upper x (domain W F f)) (r : Tag f x i b) : head W f (x,i) b := by
  refine ⟨r,?_⟩
  rcases r with ⟨_,rfl⟩|⟨_,_,_,t⟩
  · exact .inl rfl
  exact .inr (refMem c ((domainAt W F f x).mp h).2 t)

include facts in
theorem letters (c : Chart G (axis W) (Update f) F) (p : Paid P) (t : Terminal W f L) :
    Table.Letters f D := by
  refine ⟨namesPaid W,p,.inr (stamped W _),(notAbsent W (stamped W _)).symm,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro b (h|h) n
    · exact (n h).elim
    exact .inl ⟨rfl,.inl h⟩
  · exact fun x h => source f ((domainAt W F f x).mp h).1
  · intro x i b d u v
    exact refUnique f facts ((lookupAt f x i b).mp u) ((lookupAt f x i d).mp v)
  · intro x i j b d h l u v
    have y := ((domainAt W F f x).mp h).2
    have r := (lookupAt f x i b).mp u
    have s := (lookupAt f x j d).mp v
    exact .inr ⟨refMem c y s,refMem c y r,ordered facts c y r s l⟩
  · intro x y i j b d h k u v l
    apply (compareAt W f L x i y j).mpr
    exact (lexStep facts).mpr (.inl ⟨b,d,memHead W F f c h ((tagAt W F f w C H P α _ _ _).mp u),
      memHead W F f c k ((tagAt W F f w C H P α _ _ _).mp v),.inl l⟩)
  · intro x y i j _ _ u v
    exact lexIrr facts t (lexTrans facts t ((compareAt W f L x i y j).mp u)
      ((compareAt W f L y j x i).mp v))
  intro x y i j k r J _ _ a b u v
  have g : head W f (x,i) (stamp G α) :=
    ⟨.inr ⟨k,_,a,(lookupAt f x k _).mp u⟩,.inr (stamped W _)⟩
  have h : head W f (y,j) (stamp G α) :=
    ⟨.inr ⟨r,J,b,(lookupAt f y r _).mp v⟩,.inr (stamped W _)⟩
  have e := erase facts (L:=L) g h ⟨k,a⟩
  rw [bareIff (a:=(y,j)) (k:=r) (J:=J) b] at e
  exact (compareAt W f L x i y j).trans (e.trans (or_congr Iff.rfl
    (and_congr Iff.rfl (compareAt W f L x (R.S i) y (R.S j)).symm)))

end
end R5TRBooks
