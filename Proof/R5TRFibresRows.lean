import R5TRRegistration
import R5TRReadback

/-! The carrier is exactly the union of the rows of the recursive chart.
The comparison on this carrier uses the complete frozen word. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRFibres
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R)
  (D : Frozen G) {N : Axis M} (a : Paid N) (F : M.F) (n : ℕ)

def T := D.rows f n (written G a F)

theorem read (p : M.R) (j : M.N) (x : M.R) :
    (T f D a F n).At p j x ↔ Written G N F p ∧ ∃ s b d k H, p = mother G s b d ∧
      f.At s b j k H ∧ (readings path).level H = grade G n ∧ D.Whole R p b H x := by
  rw [T,D.read,written_iff]

variable {f a F n}

theorem toNative (c : Chart G N (Update f) F) {p x : M.R} {j : M.N}
    (u : (T f D a F n).At p j x) :
    ∃ s b d k H, p = mother G s b d ∧ f.At s b j k H ∧
      (readings path).level H = grade G n ∧ D.Whole R p b H x ∧
      (actualRows f a F n).At p j (G.numeral H) := by
  obtain ⟨⟨_,h,w⟩,s,b,d,k,H,rfl,v,e,g⟩ := (read f D a F n _ _ _).mp u
  exact ⟨s,b,d,k,H,rfl,v,e,g,(actualAt a c _ _ _ _).mpr
    ⟨⟨_,h,w⟩,offered f (chartRegistered c h w) v e⟩⟩

theorem toFrozen (facts : Facts M) (c : Chart G N (Update f) F) {p y : M.R} {j : M.N}
    (u : (actualRows f a F n).At p j y) :
    ∃ s b d k H, p = mother G s b d ∧ f.At s b j k H ∧
      (readings path).level H = grade G n ∧ y = G.numeral H ∧
      ∃! x, (T f D a F n).At p j x ∧ D.Whole R p b H x := by
  obtain ⟨w,v⟩ := (actualAt a c _ _ _ _).mp u
  obtain ⟨raw,s,b,l,⟨x,d,z⟩,k,H,h,e⟩ := (f.rowsAt n (rawRows f) _ _ _).mp v
  obtain ⟨rfl,t⟩ := G.pair_eq (G.pair_eq z).2
  obtain rfl := G.numeral_inj t
  obtain ⟨reg,_⟩ := (rawAt f _ _ _).mp raw
  have k' := (actualFinite facts a c n).unique _ _ _ _ u
    ((actualAt a c _ _ _ _).mpr ⟨w,offered f reg h e⟩)
  obtain ⟨z',g,uniq⟩ := D.existsWhole R (mother G s b d) b H
  exact ⟨s,b,d,k,H,rfl,h,e,k',z',⟨(read f D a F n _ _ _).mpr
    ⟨w,_,_,_,_,_,rfl,h,e,g⟩,g⟩,fun y t => uniq y t.2⟩

theorem sameSlots (facts : Facts M) (c : Chart G N (Update f) F) (a : Paid N)
    (n : ℕ) (p : M.R) (j : M.N) :
    (∃ x, (T f D a F n).At p j x) ↔ ∃ y, (actualRows f a F n).At p j y := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,u⟩ := toNative D c h
    exact ⟨_,u⟩
  rintro ⟨y,h⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,x,⟨v,_⟩,_⟩ := toFrozen D facts c h
  exact ⟨_,v⟩

/-- The same whole q is essential. No comparison or distinctness is needed. -/
theorem noSameGrade (facts : Facts M) (c : Chart G N (Update f) F)
    {q : M.R} (s : ∀ i, (T f D a F n).Offer (G.col q i)) (tok t : M.R) (cmp : M.F) :
    ¬ ((fullTarget f a F (grade G n) cmp).row (G.pair q tok)).has t := by
  intro h
  obtain ⟨i,e⟩ := actualLocate facts c ⟨tok,rfl⟩ h
  obtain ⟨_,r,k⟩ := f.entrance (actualEntrance h)
  exact k (f.strict facts (s i) (f.hitEdge (D.sources f n _) (s i) e) r)

end
end R5TRFibres
