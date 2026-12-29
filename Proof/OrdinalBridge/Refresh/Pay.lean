import OrdinalBridge.Refresh.Load

/-! Retain the restart prefix through the original payment transcripts.
Each result still uses Incoming.Trace, Route and Payment. -/
set_option autoImplicit false
namespace WeakRelay.LinkFair.Refresh
open OmegaY YNext.TreeBook Incoming
open YNext.TreeBook.Table.Ledger (Travel)
open Projection (text work)
open IBLP.Shift (R)
noncomputable section
variable {E P N K n m c x y u r d v M : ℕ} {F G H : Frame} {a : Row}
  {z w : ℕ → List ℕ} {X Y Z V₀ : IBLP.Diagram}

theorem replayHeld (e : YNext.TreeBook.Edits K n F G) (f : Grid F K E z)
    (s : IBLP.Path IBLP.D X) (v : Held V₀ X (text z F.width) (work e+m)) :
    ∃ Y w, Trace E e X z Y w ∧ Grid G K E w ∧ Held V₀ Y (text w G.width) m ∧ ∀ x, x<n → w x=z x := by
  induction e generalizing X z m with
  | refl p => rw [work,Nat.zero_add] at v;exact ⟨X,z,.refl p,f,v,fun _ _ => rfl⟩
  | step l p =>
    obtain ⟨w,g,b,q⟩ := pay f p
    obtain ⟨Y,u,y⟩ := playHeld (q _ le_rfl) s v
    exact ⟨Y,w,.step l p f g v.board y.board u,g,y,fun _ h => b _ (h.trans_le l)⟩
  | thenDo e g a b =>
    rw [work,Nat.add_assoc] at v
    obtain ⟨Y,w,t,k,d,h⟩ := a f s v
    obtain ⟨Z,w',t',k',d',h'⟩ := b k (s.trans t.runs.path) d
    exact ⟨Z,w',.join t t',k',d',fun x l => (h' x l).trans (h x l)⟩

theorem strokeHeld (p : Stroke F G K c u a) (bd : G.width≤N) (f : Grid F K (extra K E N) z)
    (s : IBLP.Path IBLP.D X) (b : Held V₀ X (text z F.width) (costStroke p+m)) :
    ∃ Z w, Spliced p E N X z Z w ∧ Grid G K E w ∧ Held V₀ Z (text w G.width) m := by
  rw [costStroke,Nat.add_assoc,Nat.add_assoc] at b
  obtain ⟨B,q,h,g,v,_⟩ := replayHeld p.align.edit f s b
  obtain ⟨t,k,e,l,y⟩ := paste_pay p.align (p.edit.width.symm.trans_le bd) f g
  rw [f.size_eq p.align.orig.toSound p.uw p.cu] at y
  obtain ⟨C,r,d⟩ := playHeld y (s.trans h.runs.path) v
  obtain ⟨Z,w,j,o,b',a'⟩ := replayHeld p.edit k ((s.trans h.runs.path).trans r.path) d
  exact ⟨Z,w,⟨B,C,q,t,h,g,r,k,e,l,⟨_,by rw [p.edit.width];exact d.board⟩,j,a'⟩,o,b'⟩

theorem travelHeld (p : Travel K F G) (bd : G.width≤N) (E : ℕ) :
    ∃ n, ∀ {X z m}, Grid F K (budget K E N F.width) z → IBLP.Path IBLP.D X →
      Held V₀ X (text z F.width) (n+m) → ∃ Y w, Route K E N F X z G Y w n ∧
        Grid G K (budget K E N G.width) w ∧ Held V₀ Y (text w G.width) m := by
  induction p with
  | refl => exact ⟨0,fun f _ t => ⟨_,_,.stay,f,by simpa using t⟩⟩
  | step p =>
    refine ⟨costStroke p,?_⟩
    intro X z m f s t
    obtain ⟨Y,w,v,g,r⟩ := strokeHeld p bd (f.weaken (budget_step p bd)) s t
    exact ⟨Y,w,.step p v,g,r⟩
  | thenDo _ q a b =>
    obtain ⟨i,l⟩ := a ((travel_le q).trans bd)
    obtain ⟨j,u⟩ := b bd
    refine ⟨i+j,?_⟩
    intro X z m f s t
    rw [Nat.add_assoc] at t
    obtain ⟨Y,w,v,g,r⟩ := l f s t
    obtain ⟨Z,w',v',g',r'⟩ := u g (s.trans v.runs.path) r
    exact ⟨Z,w',.join v v',g',r'⟩

theorem trimHeld (h : n<H.width) (b : H.width≤N) (o : Sound H K) (g : Grid H K (extra K E N) z)
    (p : IBLP.Path IBLP.D X) (f : Held V₀ X (text z H.width) (m+1)) :
    Grid (shorten H n) K E z ∧ Held V₀ X (text z n) (m+1) ∧ Refresh.Ready V₀ X (text z n) := by
  refine ⟨fun x l => (g _ (lt_trans l h)).retain ((lt_trans l h).trans_le b) rfl rfl,?_⟩
  obtain ⟨v,L,e,l⟩ := (g n h).first o h
  have pos : 0<v := (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)).trans_le l
  obtain ⟨i,iv⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [text_part z h.le,part,show H.width-n=H.width-n-1+1 by omega,List.range'_succ,
    List.flatMap_cons,e,iv,List.cons_append] at f
  exact f.reserve p

theorem downHeld (d : Down K G F) (b : G.width≤M) (g : Grid F K (allot K E (2*M)) z)
    (s : Refresh.Ready V₀ X (text z F.width)) :
    ∃ Y w, Payment K E (2*M) F X z G Y w ∧ Grid G K E w ∧
      Held V₀ Y (text w G.width) 1 ∧ Refresh.Ready V₀ Y (text w G.width) := by
  obtain ⟨A,B,⟨e⟩,t,h⟩ := d
  obtain ⟨H,c,S,eq,⟨p⟩,rfl,q⟩ := h.nonempty
  change B.width≤M at b
  have bd : H.width≤2*M := by rw [p.size];omega
  let P := extra K E (2*M)
  obtain ⟨i,v⟩ := travelHeld (t.thenDo (.step p)) bd P
  obtain ⟨U,l,r,j⟩ := s.fund (work e+i)
  rw [Nat.add_assoc] at j
  have g' : Grid F K (budget K P (2*M) A.width) z := by
    apply g.weaken
    unfold allot budget
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
  obtain ⟨V,y,k,a,f,_⟩ := replayHeld e g' (s.valid.trans l) j
  have ok := (s.valid.trans l).trans k.runs.path
  obtain ⟨Y,w,u,g'',f'⟩ := v a ok f
  have gp : Grid H K P w := g''.weaken (Nat.le_add_right _ _)
  exact ⟨Y,w,⟨A,B,H,e,c,S,p,t,eq,rfl,bd,U,V,y,i,l,r,k,u,f'.board⟩,
    trimHeld q bd p.target.toSound gp (ok.trans u.runs.path) f'⟩

#print axioms replayHeld
#print axioms strokeHeld
#print axioms travelHeld
#print axioms trimHeld
#print axioms downHeld
end
end WeakRelay.LinkFair.Refresh
