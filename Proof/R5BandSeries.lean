import R5BandShift

/-! 一份固定的秩上界同时控制连续复制的所有有限项。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
namespace R5Band
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OrdinalBridge
open OrdinalBridge.TbmsLower.Higher.Multi
open OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open R5KBandsIterate (ord pos inc under Anchor)
open R5KPriceRanks.Moving (C)
variable {V W Y : Diagram} {p t E : C} {G : Next.Root} {k : ℕ}

def Bounds (G : Next.Root) (a : Ordinal.{0}) := ∀ {X : Diagram},
  0 < X.length → R X < a → Path IBLP.D (front G X) → R (front G X) < a

def Supported (k : ℕ) (G : Next.Root) := ∀ {t p E : C},
  Anchor k t p E → 0 < pos ord t → Bounds G (pos ord p)

theorem reserve {a b : Ordinal.{0}} (e : Anchor k t p E) (l : a < pos ord t) (u : b < pos ord p) :
    ∃ s x, pos ord s = a ∧ b < pos ord x ∧ Anchor k s x p ∧ pos ord x < pos ord p := by
  obtain ⟨s,f⟩ := R5KBandsIterate.name ord (l.trans (under ord _))
  obtain ⟨z,h⟩ := R5KBandsIterate.name ord (u.trans (under ord _))
  obtain ⟨x,m,g,v⟩ := e.drop ((inc ord).lt_iff_lt.mp (f.trans_lt l)) ((inc ord).lt_iff_lt.mp (h.trans_lt u))
  exact ⟨s,x,f,h.symm.trans_lt (inc ord v),g,inc ord m⟩

theorem basic : Supported 2 block := by
  intro t p E e l V v b r
  obtain ⟨_,_,_,a,h,u⟩ := reserve e l b
  exact (inside r h v a).trans_lt u

theorem slide_lift (v : 0 < V.length) (w i : ℕ) :
    Nested.Lift (slide (V.length+1) w i) V.length (i*w) := by
  refine ⟨if_pos (by omega),if_pos (by omega),?_,fun _ h => if_neg (by omega)⟩
  intro a b l;unfold slide;split_ifs <;> omega

theorem series_next (G : Next.Root) (v : 0 < V.length) (i : ℕ) :
    series V (G.body V.length) (i+1) = front G (series V (G.body V.length) i) := by
  rw [series,front,series_len,tile,G.move (slide_lift v _ _)]

theorem stepped (r : Path IBLP.D (latch V W)) (i : ℕ) : Path IBLP.D (series V W i) := by
  match i with
  | 0 => exact (r.trans (Path.append _ _)).trans (Path.append _ _)
  | 1 => rw [series_one];exact r.trans (Path.append _ _)
  | j+2 => rw [←full_latch r];exact r.next _ ((sound030.ofPath r).always _)

def wrap (G : Next.Root) : Next.Root where
  body u := G.body u ++ [link (u+1) (u+(G.body u).length+1)]
  nz := by simp
  move := by
    intro u n f l
    have a : (G.body (u+n)).length = (G.body u).length := by rw [←G.move l,List.length_map]
    have h : f (u+(G.body u).length+1) = u+n+(G.body u).length+1 := by
      rw [l.high _ (by omega)];omega
    simp only [List.map_append,G.move l,link,pushLine,List.map_cons,List.map_nil,l.next,a,h]

theorem wrapped (G : Next.Root) (V : Diagram) : front (wrap G) V = latch V (G.body V.length) := by
  simp only [front,wrap,latch,List.length_append,List.append_assoc]

theorem wrap_le {a : Ordinal.{0}} (s : Bounds G a) (v : 0 < V.length) (u : R V < a)
    (r : Path IBLP.D (front (wrap G) V)) : R (front (wrap G) V) ≤ a := by
  rw [wrapped] at r ⊢
  have h (j : ℕ) : R (series V (G.body V.length) j) < a := by
    induction j with
    | zero => exact u
    | succ i ih =>
      have m := stepped r (i+1)
      rw [series_next G v] at m ⊢
      exact s (by rw [series_len];omega) ih m
  rw [limit_latch r];exact Ordinal.iSup_le fun i => (h (i+2)).le

theorem upgrade (s : Supported (k+1) G) : Supported (k+2) (wrap G) := by
  intro t p E a _ V v u r
  have b := a.down
  obtain ⟨_,_,f,q,e,h⟩ := reserve b u u
  have a0 := (r.trans (Path.append V _))
  have c := rank_pos (sound030.ofPath a0) (List.ne_nil_of_length_pos v)
  exact (wrap_le (s e (c.trans_eq f.symm)) v q r).trans_lt h

def stages (n : ℕ) : Next.Root := Nat.rec (motive:=fun _ => Next.Root) block (fun _ G => wrap G) n

theorem stages_bound (n : ℕ) : Supported (n+2) (stages n) := by
  induction n with
  | zero => exact basic
  | succ n ih => exact upgrade (k:=n+1) ih

theorem low (k : ℕ) (e : Anchor k p p E) : R5KBandsIterate.Root p p E := by
  induction k with
  | zero => exact e
  | succ k ih => exact ih e.down

open R5KLowerRestart.FairRun (graph)
open R5KBandsIterate (endpoint anchor Root)

theorem floor_bound (n : ℕ) (r : Path IBLP.D (front (stages n) J)) :
    R (front (stages n) J) < endpoint ord (5+2*(n+2)) := by
  letI := ord
  obtain ⟨v,⟨p,m,e⟩,t⟩ := R5KGraphCeiling.atFloor ord (5+2*(n+2))
  have sm : v < graph.a := (typein_lt_typein _).mp
    (t.trans_lt ((R5KGraphCeiling.below ord _).trans_le (R5KGraphCeiling.upper ord)))
  let a : C := ⟨p,m.trans sm⟩
  let b : C := ⟨v,sm⟩
  have h := anchor (k:=n+2) (p:=a) (E:=b) e
  have j : R J < pos ord a := YNext.Omega.J_upper.trans_lt (Root.starts ord (low _ h))
  exact (stages_bound n h (bot_le.trans_lt j) (by decide : 0 < J.length) j r).trans
    ((R5KGraphCeiling.subrank ord a).trans_lt (((typein_lt_typein _).mpr m).trans_eq t))
end R5Band
