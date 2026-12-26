import R5TRNeighborsCases
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TRNeighbors
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open R5TRSplit
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window)
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) {D : Frozen G}
  {W : Window G} {F : M.F} {p q x y : M.R} {n : ℕ} {i a H b J j l r k s t d z : M.N}

variable {f} {A tag : M.R} {L U : M.N}
open R5TRPrice (cost costAt history dropAt)
variable {tok u v γ : M.R}

theorem recover (facts : Facts M) (chart : Chart G (axis W) (Update f) F)
    (w : HasW G)
    (token : G.edge (tokens W F) q tok) (past : ¬ Current G v)
    (used : (children f (frozen W f facts) W F q tok w).Used v u) :
    ∃ x y, Located f q u x ∧ cost f x < cost f y ∧
      ((fourth G v = stop G ∧ ClosedPair f x y) ∨ ∃ γ, fourth G v = oldSymbol G γ ∧
        OldPair f γ x y ∧ ∀ C S, (firstPool W F f C S γ).has x ∧ (firstPool W F f C S γ).has y) := by
  obtain ⟨word,h⟩ := used
  obtain ⟨rfl,z,s,a,j,d,k,H,i,eq,src,lt,key,target⟩ := (represents facts w).mp h
  have no := fun l => past ((currentIff f facts src lt key).mpr l)
  obtain rfl := (target.resolve_right (fun h => no h.1)).2
  obtain ⟨tag,⟨mem,e⟩,_⟩ := ((tokenAt W F _ _).mp token).1 z
  rw [eq,name,(Rows.fields _ _ _).2] at e
  obtain ⟨_,L,U,A,log,g⟩ := chartRegistered chart mem e
  obtain ⟨rfl,rfl,rfl⟩ := motherInj g
  simp only [fourthAt (f:=f)]
  obtain ⟨_,col,head',entry,res,_⟩ := rootAt facts src lt
  rcases head'.2.2.2 with ⟨cut,_,empty⟩|cut
  · have start := (laws R facts _ _ _ (R.S i)).1 lt
    have pos := start.2.2 (by rw [R.s]; exact R.M.lt_next _)
    have h := frontAt R facts _ _ _ _ pos (not_lt.mpr (bounds facts lt).2) start.2.1
    obtain ⟨x,y,v,cost',l⟩ := closedPair facts log src lt eq ⟨_,col,cut⟩
    exact ⟨x,y,v,l,.inl ⟨rawZero f facts key ((h.2 empty).2.1 cut),cost'⟩⟩
  have nonend : G.col word (three R) ≠ stop G := by
    have ne : program pr_cut R (body R (R.M.atIndex U L) H i) ≠ R.zero := by
      intro g
      rw [g] at cut
      have nil : program pr_first R R.zero = R.zero :=
        transfer facts R (P:=fun B _ => program pr_first B B.zero = B.zero)
          (by track_pr) (by intro _; action_std; rfl) R.zero
      rw [nil,R.z,R.s] at cut
      exact ((R.M.zero _).trans_lt (R.M.lt_next _)).ne cut
    have start := (laws R facts _ _ _ (R.S i)).1 lt
    have pos := start.2.2 (by rw [R.s]; exact R.M.lt_next _)
    have h := frontAt R facts _ _ _ _ pos (not_lt.mpr (bounds facts lt).2) start.2.1
    have empty := of_not_not fun h' => past ((isCurrent f word).mpr (.inl (rawOne f facts key (h.1 h'))))
    rw [pigmentAt f facts (key _) ((h.2 empty).2.2 ne)]
    exact fun u => apart G _ _ u.symm
  obtain ⟨r,J,l,raw',slot,step⟩ := rootResponse facts chart mem e src lt key past nonend
  obtain ⟨x,y,E,B,C,V,pref,pre,last',sig,ex,ey,pool,less,_⟩ :=
    poolPair facts chart w mem e l step entry res
  exact ⟨x,y,⟨_,_,_,_,_,_,_,_,_,eq,src,lt,rfl,ex,inherited log l pre sig ex⟩,less,
    .inr ⟨_,raw',⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,log,src,lt,l,rfl,slot,step,pref,pre,last',sig,ex,ey⟩,pool⟩⟩
end
end R5TRNeighbors
