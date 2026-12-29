import OrdinalBridge.OmegaExit.Decorate

/-! 原版地址上，把原来的两点控制向上推进到以第一枚星块为根的全图重复。 -/
set_option autoImplicit false
namespace OmegaExit
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OrdinalBridge
open OmegaY.PTO (b omegaType)
open OrdinalBridge.TbmsLower.Higher.Multi Next Relift
noncomputable section
variable {V A : Diagram} {C : Root}

def stars : Root where
  body := Relift.packet
  nz := by intro u; simp [Relift.packet]
  move := by
    intro u n f l
    have h (i : ℕ) (p : 0 < i) : f (u+i) = u+n+i := by rw [l.high _ (by omega)];omega
    simp only [Relift.packet,resetRows,cap,closing,Marked.tri,Marked.low,Marked.arc,Marked.high,Marked.tag,
      List.map_append,List.map_cons,List.map_nil,pushLine,l.zero,l.one,h 1 (by decide),h 2 (by decide),
      h 3 (by decide),h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide),
      h 8 (by decide),h 9 (by decide),h 10 (by decide)]

theorem fit_stars : FitsRoot stars := by
  intro β c V v a p
  change Path D (V ++ Relift.packet V.length) at p
  change R (V ++ Relift.packet V.length) < β
  rw [← packet_eq] at p ⊢
  obtain ⟨b,m,t⟩ := cover_bound c.1 c.2 a
  exact (t ((stem_continue V).cover v (stem_len V) p)).trans_lt m

section General
variable {X : Type} [LinearOrder X] [WellFoundedLT X] [Countable X]
local notation "rk" => typein ((· < ·) : X → X → Prop)

theorem control_bound (W : OmegaY.PTO.Bands 2 2 X) (c : FitsRoot C) (v : 0 < V.length)
    (l : R V < rk W.p) (p : Path D (V ++ C.body V.length ++ A))
    (h : Forest.Head (V.length+1) (V.length+1) (V ++ C.body V.length).length A) :
    R (V ++ C.body V.length ++ A) < rk W.p := by
  obtain ⟨t,et⟩ := typein_surj _ (l.trans (typein_lt_type _ _))
  obtain ⟨z,tz,zp,s⟩ := (Guard.start W).self ((typein_lt_typein _).mp (et.trans_lt l))
  have a := et.symm.trans_lt ((typein_lt_typein _).mpr tz)
  have r := (sound030.ofPath (p.trans (Path.append _ _))).rows
  have u := sound030.ofPath p
  rw [expand_lim u (Forest.head_pos h)]
  refine lt_of_le_of_lt (Ordinal.iSup_le_iff.mpr ?_) ((typein_lt_typein _).mpr zp)
  intro n
  have pn := p.next (n+2) (u.always _)
  rw [Forest.head_op h (C.nz _) r p] at pn ⊢
  exact (s.repeat c v a r _ pn).le
end General

theorem gamma_bound (c : FitsRoot C) (v : 0 < V.length)
    (l : R V < OmegaY.PTO.Fair.gamma 2 1) (p : Path D (V ++ C.body V.length ++ A))
    (h : Forest.Head (V.length+1) (V.length+1) (V ++ C.body V.length).length A) :
    R (V ++ C.body V.length ++ A) < OmegaY.PTO.Fair.gamma 2 1 := by
  let o := IsWellOrder.linearOrder (OmegaY.PTO.Fair.Lt 2 1)
  let d : @OmegaY.PTO.Fair.Naming 2 1 ℕ o := ⟨Equiv.refl _,fun _ _ => Iff.rfl⟩
  exact @control_bound V A C ℕ o ⟨OmegaY.PTO.Fair.wellFounded _ _⟩ inferInstance d.witness c v l p h

def suffix8 := [2,0,3,0,0,1,1,1,2,2,0] ++ List.replicate 8 1
def point := run op (ones 11) suffix8

theorem point_path : Path D point := below_run (below_run (.here _) (List.replicate 11 1)) _

def ctrl (V : Diagram) := [Line.mk 2 [0,1,V.length+1,(V ++ stars.body V.length).length+1] []]

theorem control (V : Diagram) : Forest.Head (V.length+1) (V.length+1)
    (V ++ stars.body V.length).length (ctrl V) := .pair _ _

set_option maxRecDepth 24576
set_option maxHeartbeats 8000000

theorem point_eq : point = B ++ stars.body B.length ++ ctrl B := by cbv

theorem at_one : op point 1 = finalPoint := rfl

theorem below : R point < OmegaY.PTO.Fair.gamma 2 1 := by
  have p := point_path
  rw [point_eq] at p ⊢
  have l := (FairSeed.small_window.2.2.2.2.trans (FairSeed.two_bounds 1).2.1).trans
    ((typein_lt_type _ _).trans (OmegaY.PTO.Fair.gamma_gap 2 0))
  exact gamma_bound fit_stars (by decide) l p (control _)

theorem at_many (n : ℕ) : op point (n+2) = repeatFrom target 6 (n+2) := by
  have p := point_path
  rw [point_eq] at p ⊢
  have r := (sound030.ofPath (p.trans (Path.append _ _))).rows
  rw [Forest.head_op (control B) (stars.nz _) r p,target_eq,packet_eq]
  rfl

theorem address : R (fromLimit 0 ([3,0] ++ List.replicate 11 1 ++ repeatSuffix)) <
    R (fromLimit 0 ([3,0] ++ List.replicate 11 1 ++ suffix8)) ∧
    R (fromLimit 0 ([3,0] ++ List.replicate 11 1 ++ suffix8)) < OmegaY.PTO.Fair.gamma 2 1 ∧
    OmegaY.PTO.Fair.gamma 2 1 < b 3 ∧ b 3 < omegaType := by
  exact ⟨step_lt (sound030.ofPath point_path) ⟨by change point ≠ [];rw [point_eq];decide,1,at_one.symm⟩,below,
    (typein_lt_type _ _).trans (OmegaY.PTO.fixed_fair_lt 2 1),OmegaY.PTO.rho_lt (OmegaY.PTO.root 3)⟩

#print axioms fit_stars
#print axioms control_bound
#print axioms gamma_bound
#print axioms point_path
#print axioms point_eq
#print axioms at_one
#print axioms at_many
#print axioms below
#print axioms address
end
end OmegaExit
