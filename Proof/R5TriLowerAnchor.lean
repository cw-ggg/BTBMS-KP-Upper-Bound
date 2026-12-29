import R5TriLowerLadder
import R5TbmsAttach

/-! 任意基图上的十八行块。按装饰秩降锚点，控制全体反复嵌入。 -/
set_option autoImplicit false
noncomputable section
namespace R5TriLower
open IBLP IBLP.WF030 IBLP.Shift Ordinal
open OrdinalBridge.TbmsLower.Higher.Multi R5KBandsIterate
open R5KPriceRanks.Moving (C val)
open R5Tbms (Reopen crownRoot reusable_packet decorate)
open Forest (attach)
variable {t p E : C} {V Y : Diagram} {G : Next.Root} {k : ℕ}

def Works (k : ℕ) (G : Next.Root) := ∀ {t p E : C}, Anchor k t p E →
  ∀ {V : Diagram}, 0 < V.length → R V < pos ord p → Path IBLP.D (V ++ G.body V.length) →
    R (V ++ G.body V.length) < pos ord p

def opening (u : ℕ) : Diagram := R5Tbms.packet u ++
  [⟨2,[0,1,u+1,u+13],[]⟩,⟨3,[0,1,u+1,u+13,u+14],[]⟩]

def block : Next.Root where
  body u := opening u ++ Reach.pack (u+13) (u+14) (u+14)
  nz := by intro u;simp [opening]
  move := by
    intro u n f l
    have move (i : ℕ) (a : 0 < i) : f (u+i) = u+n+i := by rw [l.high _ (by omega)];omega
    have high : Nested.Lift f (u+14) n := ⟨l.zero,l.one,l.mono,fun _ h => l.high _ (by omega)⟩
    have old := crownRoot.move l
    change (R5Tbms.packet u).map (pushLine f) = R5Tbms.packet (u+n) at old
    simp only [opening,List.map_append,old,List.map_cons,List.map_nil,pushLine,l.zero,l.one,
      move 1 (by decide),move 13 (by decide),move 14 (by decide),Reach.pack_move high,
      show u+14+n=u+n+14 by omega]

theorem opening_run (v : 0 < V.length) (pv : Path IBLP.D V) :
    Reopen (R V) crownRoot ((⟨V.length+1,[]⟩ : Nested.Key).add (V.length+13) (V.length+14) (V.length+14))
      (V.length+14) (V ++ opening V.length) := by
  have a : Reopen (R V) crownRoot Nested.blank 0 V := .seed pv v le_rfl
  have b := a.init.next (.inl (.pair _ _ (Nat.zero_lt_succ _)))
  have len : (V ++ crownRoot.body V.length).length = V.length+12 := by rw [List.length_append];rfl
  rw [len] at b
  have c := b.next (.inl (.triple _ _ _ (by simp)))
  rw [List.length_append,len,List.length_singleton,List.append_assoc,List.append_assoc] at c
  exact c

theorem block_works : Works 2 block := by
  intro t p E e V v hv path
  obtain ⟨b,l,h⟩ := local_room e hv
  let X := V ++ opening V.length
  have len : X.length = V.length+14 := by unfold X;rw [List.length_append];rfl
  have eq : V ++ block.body V.length = Marked.start X (V.length+13) := by
    change V ++ (opening V.length ++ _) = _
    rw [←List.append_assoc,Marked.start,List.append_assoc X];rfl
  rw [eq] at path ⊢
  have act : 0 < (active (Marked.start X (V.length+13))).pivot := by
    rw [Marked.start,lastLine];exact Nat.zero_lt_succ _
  rw [expand_lim (sound030.ofPath path) act]
  refine lt_of_le_of_lt (Ordinal.iSup_le ?_) l
  intro n
  have exp : op (Marked.start X (V.length+13)) (n+2) = X ++ Marked.ladder (V.length+13) (n+2) := by
    let c := V.length+13
    have u : (X ++ Marked.tri c).length = c+3+1 := by rw [List.length_append,len];rfl
    rw [expand_op act,expand,Link.copies_tail,Marked.slide (c:=c) len,Marked.raw u,
      show (Marked.start X c).length-1 = (X ++ Marked.tri c).length by simp [Marked.start],List.drop_left,
      show (Marked.start X c).dropLast = X ++ Marked.tri c from List.dropLast_concat,
      Marked.ladder.eq_2 c (n+1),←List.append_assoc]
    exact Next.dry_ladder u _ _
  have q := path.next (n+2) ((sound030.ofPath path).always _)
  rw [exp] at q ⊢
  obtain ⟨_,_,r⟩ := issue (opening_run v ((q.trans (Path.append ..)).trans (Path.append ..))) len (n+2)
  exact h r reusable_packet q


theorem times (v : 0 < V.length) (hv : R V < pos ord p)
    (pay : ∀ {U : Diagram}, 0 < U.length → R U < pos ord p → Path IBLP.D (U ++ G.body U.length) →
      R (U ++ G.body U.length) < pos ord p)
    (i : ℕ) (r : Path IBLP.D (TR.series V (G.body V.length) i)) :
    R (TR.series V (G.body V.length) i) < pos ord p := by
  induction i with
  | zero => exact hv
  | succ i ih =>
    rw [TR.series,R5Tbms.tile_eq G v] at r ⊢
    exact pay (by rw [TR.series_len];omega) (ih (r.trans (Path.append ..))) r

theorem decorated (a : Works k G) (e : Anchor (k+1) t p E) (py : Path IBLP.D Y)
    (ly : R Y < pos ord t) (v : 0 < V.length) (hv : R V < pos ord p)
    (path : Path IBLP.D (V ++ attach V.length (G.body V.length) Y)) :
    R (V ++ attach V.length (G.body V.length) Y) < pos ord p := by
  induction hy : R Y using WellFoundedLT.induction generalizing t p E Y V with
  | ind b ih =>
    by_cases ne : Y = []
    · subst Y
      simp only [attach,List.map_nil,List.append_nil] at path ⊢
      exact a e.down v hv path
    obtain ⟨s,hs⟩ := name ord (ly.trans (under ord t))
    obtain ⟨z,hz⟩ := name ord (hv.trans (under ord p))
    obtain ⟨x,xp,f,zx⟩ := e.drop ((inc ord).lt_iff_lt.mp (hs.trans_lt ly))
      ((inc ord).lt_iff_lt.mp (hz.trans_lt hv))
    have st := Forest.tail_step (G.nz _) py ne path
    rw [expand_lim (sound030.ofPath path) (st 0).1]
    refine lt_of_le_of_lt (Ordinal.iSup_le ?_) (inc ord xp)
    intro i
    obtain ⟨r,eq⟩ := (st i).2
    have q := path.next (i+2) ((sound030.ofPath path).always _)
    have u := step_lt (sound030.ofPath py) (Y:=op Y (i+2)) ⟨ne,_,rfl⟩
    rw [eq] at q ⊢
    exact (times (G:=decorate G (op Y (i+2))) v (hz.symm.trans_lt (inc ord zx))
      (fun v h r => ih _ (u.trans_eq hy) f (py.next _ ((sound030.ofPath py).always _))
        (u.trans_eq hs.symm) v h r rfl) _ q).le

#print axioms block_works
#print axioms decorated
end R5TriLower
