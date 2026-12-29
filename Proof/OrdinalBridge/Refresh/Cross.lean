import OrdinalBridge.Refresh.Pay

/-! A single physical interval pays any chosen finite bound on the target
width, including the edge that crosses the previous threshold. -/
set_option autoImplicit false
namespace WeakRelay.LinkFair.Refresh
open OmegaY YNext.TreeBook Incoming
open Projection (text)
open IBLP (Diagram D)
open IBLP.Shift (R)
open Relation (ReflTransGen)
noncomputable section
variable {K r M n : ℕ} {p : Play K r} {a b t : Point p} {V X Y Z : Diagram} {L : List ℕ}

theorem Held.above (g : Held V X L (n+1)) (s : IBLP.Path D X) : R V < R X := by
  obtain ⟨b,z,t,sub,h,_,_,_,u⟩ := g
  apply IBLP.Shift.proper_lt (IBLP.WF030.sound030.ofPath s) sub
  intro e
  cases u with
  | snoc f l q _ => have := f.low;rw [e] at h;omega

def Bank (V : Diagram) (M : ℕ) (a : Point p) (X : Diagram) :=
  ∃ z, Grid a.table K (funds K M a.table) z ∧ Held V X (text z a.table.width) 1 ∧
    Refresh.Ready V X (text z a.table.width)

theorem Bank.close (g : Bank V M a X) :
    IBLP.Path D X ∧ V <+: X ∧ R V < R X ∧ State K M a.table X := by
  obtain ⟨z,h,w,s⟩ := g
  exact ⟨s.valid,w.kept,w.above s.valid,z,h,s.source⟩

theorem step (e : Small M b a) (s : Bank V M a X) :
    ∃ Y, Paid M (b,Y) (a,X) ∧ Bank V M b Y ∧ IBLP.Path X Y ∧ R Y < R X := by
  have g := s.close.2.2.2
  obtain ⟨z,f,_,h⟩ := s
  obtain ⟨Y,w,j,o,t,u⟩ := downHeld e.1.2 e.2 (f.weaken (funds_le e.1.2 e.2)) h
  exact ⟨Y,⟨e,g,⟨w,o,u.source⟩,z,w,j⟩,⟨w,o,t,u⟩,j.path⟩

theorem payPrefix (h : ReflTransGen (Small M) t a) (s : Bank V M a X) :
    ∃ Y, ReflTransGen (Paid M) (t,Y) (a,X) ∧ Bank V M t Y ∧ IBLP.Path X Y ∧ R Y ≤ R X := by
  induction h generalizing X with
  | refl => exact ⟨_,.refl,s,.here _,le_rfl⟩
  | tail _ e ih =>
    obtain ⟨Y,q,f,m,l⟩ := step e s
    obtain ⟨Z,v,w,n,o⟩ := ih f
    exact ⟨Z,.tail v q,w,m.trans n,o.trans l.le⟩

theorem deposit (py : IBLP.Path D Y) (u : IBLP.Path D (attach Y)) (pz : IBLP.Path D Z)
    (ne : Z ≠ []) (lt : R Z < R Y) (l : a.table.width ≤ M) :
    ∃ X, IBLP.Path (attach Y) X ∧ R X < R (attach Y) ∧ Bank (attach Z) M a X := by
  obtain ⟨_,_,_,z,g,_⟩ := point_source a l
  obtain ⟨X,e,q,w,s⟩ := arbitrary py u pz ne lt (text z a.table.width)
  exact ⟨X,e,q,z,g,w,s⟩

/-- A common source for all eligible exits is fixed before the next script.
The final strict descent to the restart prefix is available after payment. -/
theorem exits (py : IBLP.Path D Y) (u : IBLP.Path D (attach Y)) (pz : IBLP.Path D Z)
    (ne : Z ≠ []) (lt : R Z < R Y) (l : a.table.width ≤ M) :
    ∃ X, IBLP.Path (attach Y) X ∧ R X < R (attach Y) ∧ Bank (attach Z) M a X ∧
      ∀ q b, Exit q b a → b.table.width ≤ M →
        ∃ t U W, ReflTransGen (Paid M) (t,U) (a,X) ∧ Paid M (b,W) (t,U) ∧
          q a.table < b.table.width ∧ Bank (attach Z) M b W ∧
          IBLP.Path X W ∧ R W < R X ∧ IBLP.Path W (attach Z) ∧ R (attach Z) < R W := by
  obtain ⟨X,d,r,s⟩ := deposit py u pz ne lt l
  refine ⟨X,d,r,s,?_⟩
  rintro q b ⟨t,g,e,h⟩ m
  have g' : ReflTransGen (Small M) t a :=
    ReflTransGen.mono (r:=Small (p:=p) (q a.table)) (p:=Small M)
      (fun _ _ f => ⟨f.1,f.2.trans (h.le.trans m)⟩) _ _ g
  obtain ⟨U,k,w,o,i⟩ := payPrefix g' s
  obtain ⟨W,v,f,j,z⟩ := step ⟨e,m⟩ w
  exact ⟨t,U,W,k,v,h,f,o.trans j,z.trans_le i,.ofPrefix f.close.2.1,f.close.2.2.1⟩

/-- No advance bound on the landing width is needed when the new source can
be chosen after the exit. The smaller second block survives the crossing. -/
theorem cross (py : IBLP.Path D Y) (u : IBLP.Path D (attach Y)) (pz : IBLP.Path D Z)
    (ne : Z ≠ []) (lt : R Z < R Y) {q : Frame → ℕ} (e : Exit q b a) :
    ∃ X t U W, IBLP.Path (attach Y) X ∧ R X < R (attach Y) ∧
      ReflTransGen (Paid b.table.width) (t,U) (a,X) ∧ Paid b.table.width (b,W) (t,U) ∧
      Bank (attach Z) b.table.width b W ∧ IBLP.Path X W ∧ R W < R X ∧
      IBLP.Path W (attach Z) ∧ R (attach Z) < R W := by
  have l : a.table.width ≤ b.table.width := by
    obtain ⟨t,g,f,_⟩ := e
    have path : ReflTransGen (Down K) t.table a.table := g.lift Point.table (fun _ _ v => v.1.2)
    exact widths (.head f.2 path)
  obtain ⟨X,d,r,_,h⟩ := exits py u pz ne lt l
  obtain ⟨t,U,W,k,v,_,g⟩ := h q b e le_rfl
  exact ⟨X,t,U,W,d,r,k,v,g⟩

#print axioms Held.above
#print axioms Bank.close
#print axioms step
#print axioms payPrefix
#print axioms deposit
#print axioms exits
#print axioms cross
end
end WeakRelay.LinkFair.Refresh
