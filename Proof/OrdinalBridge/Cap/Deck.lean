import OrdinalBridge.Cap.FruitBranch
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.More.Deck
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Nested
open Forest (attach After join_eq tail_step)
open Reach.Cross (Foot)
open scoped Ordinal
noncomputable section
variable {a b u t n c d : ℕ} {V Y Z X : Diagram} {P : Trail} {p : Foot}

/-- Keep all four old points in front of a movable pair, including the adjacent-pair case. -/
def header (p : Foot) (a b u : ℕ) : Line := ⟨4,[p.a,p.b,p.h,p.d,a,b,u+1],[b]⟩

def packet (p : Foot) (a b u : ℕ) : Trail → Diagram
  | [] => [header p a b u]
  | Y::P => packet p a b u P ++ attach (u+span P) (spike a b u (pin u P)) Y

def strip (p : Foot) (a b u : ℕ) (P : Trail) := packet p a b u P ++ duo a b u (pin u P)

def runDeck (p : Foot) (P : Trail) : ℕ → ℕ → Diagram
  | _,0 => []
  | c,n+1 => strip p c (c+1) (c+1) P ++ runDeck p P (pin (c+1) P) n

theorem replace (p : Foot) (a b u : ℕ) (P : Trail) :
    ∃ T, packet p a b u P = header p a b u :: T ∧ body a b u P = ⟨1,[a,b,u+1],[]⟩ :: T := by
  induction P with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons Y P ih =>
    obtain ⟨T,e,h⟩ := ih
    rw [packet,body,e,h];exact ⟨_,rfl,rfl⟩

theorem packet_len (p : Foot) (a b u : ℕ) (P : Trail) : (packet p a b u P).length = span P := by
  obtain ⟨T,e,h⟩ := replace p a b u P
  rw [e,←body_len a b u,h];rfl

theorem strip_len (p : Foot) (a b u : ℕ) (P : Trail) : (strip p a b u P).length = span P+2 := by
  simp [strip,duo,packet_len]

theorem packet_empty (p : Foot) (a b u : ℕ) (P : Trail) :
    packet p a b u ([]::P) = strip p a b u P ++ [cap a b u (pin u P)] := by
  simp [packet,attach,spike,strip]

theorem move {f : ℕ → ℕ} (g : Reach.Cross.Fits p a) (lo : ∀ x, x < a → f x=x) (h : ∀ x, u < x → f x=x+n) :
    (packet p a b u P).map (pushLine f) = packet p (f a) (f b) (u+n) P := by
  obtain ⟨T,e,r⟩ := replace p a b u P
  obtain ⟨U,d,s⟩ := replace p (f a) (f b) (u+n) P
  have m := More.relocate (a:=a) (b:=b) (P:=P) h
  rw [r,s,List.map_cons,List.cons.injEq] at m
  unfold Reach.Cross.Fits at g
  rw [e,d,List.map_cons,m.2]
  simp only [header,pushLine,List.map_cons,List.map_nil,lo p.a (by omega),lo p.b (by omega),lo p.h (by omega),
    lo p.d (by omega),h (u+1) (by omega),show u+1+n=u+n+1 by omega]

theorem kept (g : Reach.Cross.Fits p a) (ab : a<b) (bu : b≤u) (X : Diagram) :
    survives X (cap a b u n) (header p a b u) b = true := by
  unfold Reach.Cross.Fits at g
  have slot : List.idxOf b (header p a b u).pts = 5 := by
    simp only [header,List.idxOf_cons_ne _ (show p.a ≠ b by omega),List.idxOf_cons_ne _ (show p.b ≠ b by omega),
      List.idxOf_cons_ne _ (show p.h ≠ b by omega),List.idxOf_cons_ne _ (show p.d ≠ b by omega),
      List.idxOf_cons_ne _ ab.ne,List.idxOf_cons_self]
  have e : (cap a b u n).ap X.length p.h = p.h := if_pos (show p.h<a by omega)
  have m : (cap a b u n).ap X.length b = n+1 := by
    rw [Line.ap,show (cap a b u n).minPt=a by rfl,show (cap a b u n).pivot=u+1 by rfl,
      if_neg (by omega),if_neg (by omega)]
    simp only [cap,List.idxOf_cons_ne _ ab.ne,List.idxOf_cons_self];rfl
  have x : (header p a b u).paired b = p.b := by rw [Line.paired,slot];rfl
  have y : (header p a b u).afterPaired b = p.h := by rw [Line.afterPaired,slot];rfl
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  rw [survives,trace,x,chase,if_neg (by omega),show (cap a j.succ u n).pivot=u+1 by rfl,
    List.find?_cons_of_pos (by simp;omega),y,e]
  simp only [m,show (cap a j.succ u n).minPt=a by rfl];simp [cap,show p.h ≤ a by omega]

theorem transfer_packet (g : Reach.Cross.Fits p a) (l : V.length=u) (ab : a<b) (bu : b≤u) (v : ValidTail P) (r : Rows X)
    (pre₀ : V ++ packet p a b u P <+: X) :
    (packet p a b u P).map (transfer X (cap a b u n)) =
    (packet p a b u P).map (pushLine ((cap a b u n).ap X.length)) := by
  induction P with
  | nil =>
    have k := kept (n:=n) g ab bu X
    rw [packet,List.map_cons,List.map_cons,transfer,show (header p a b u).marks = [b] by rfl,List.filter_cons,k,if_pos rfl];rfl
  | cons Y P ih =>
    rw [packet,←List.append_assoc] at pre₀
    have eq : (V ++ packet p a b u P).length=u+span P := by rw [List.length_append,l,packet_len]
    have pre : V ++ packet p a b u P ++ spike a b u (pin u P) <+: X := by
      rw [attach,←List.append_assoc] at pre₀;exact (List.prefix_append ..).trans pre₀
    have keep := cap_kept (n:=n) (by rw [eq];unfold pin;omega) ab bu (pin_hi u P) pre
    rw [packet,List.map_append,List.map_append,ih (fun _ h => v _ (List.mem_cons_of_mem _ h)) ((List.prefix_append ..).trans pre₀),←eq]
    congr 1
    apply List.map_congr_left
    intro w hw
    rcases decoration (a:=a) (b:=u+1) (v _ (List.mem_cons_self ..)) (rows_pre r pre) (by simp [spike]) (by omega) w hw with h|h
    · simp [spike,duo] at h
      rcases h with rfl|rfl|rfl
      · rfl
      · rfl
      rw [transfer,show (cap a b u (pin u P)).marks=[pin u P+1] by rfl,List.filter_cons,keep,if_pos rfl];rfl
    have g (x) (e : x ∈ w.marks) : survives X (cap a b u n) w x = true := by
      rw [survives,List.find?_eq_none.mpr (by
        intro z t
        have zo := (h.1 x e).2.trans_lt (chase_pos t)
        exact fun j => zo.not_gt (of_decide_eq_true j))]
    rw [transfer,List.filter_eq_self.mpr g];rfl

#print axioms move
#print axioms kept
#print axioms transfer_packet
end
end OrdinalBridge.TbmsLower.Higher.Multi.More.Deck
