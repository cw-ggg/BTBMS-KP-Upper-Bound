import R5KLowerPriceBlocks

/-! The word is kept at its actual owner. Every rule reads only its
current prefix. A bound on the widths in two given histories suffices. -/
set_option autoImplicit false
namespace R5KLowerPrice
open BTBMS
open QB.History (Path Comparable)
variable {u c b i j k n m L : Nat} {D V X Y Z : W} {A P Q : Column}

def pivot (u : Nat) (D : W) (c a : Nat) := (u+1+c,glyph (host u D) a)

def forkRows (u : Nat) (D : W) (P : Column) (c : Nat) :=
  Rows (inner D P (u+1+c)) (u+1) (host u D)

/-- A superset of the grammar. The order of the shell and its lower bound on
b need not be checked for the physical operation. -/
inductive Op (u : Nat) (D : W) : Column → W → Prop where
  | erase (A : Column) : Op u D A []
  | cut {P R : Column} {c a b : Nat} (n : Nat) (hc : c < D.length)
      (hp : P.length ≤ D.length) (rows : forkRows u D P c) (lt : b < a) :
      Op u D (P ++ pivot u D c a :: R) (batch u D c (P ++ [pivot u D c b]) (n+1))

inductive Move (u : Nat) : W → W → Prop where
  | act {D : W} {A : Column} {V : W} (op : Op u D A V) : Move u (D ++ [A]) (D ++ V)

abbrev Run (u : Nat) := Path (Move u)

theorem Move.heads (e : Move u X Y) (h : Heads u X) : Heads u Y := by
  cases e with
  | @act D A V op =>
    cases op with
    | erase => rw [List.append_nil]; exact h.left
    | @cut P R c a b _ hc =>
      apply batch_heads h.left hc
      have lead := h.last
      cases P with
      | nil =>
        obtain ⟨_,_,g⟩ := lead
        rw [List.nil_append,List.cons.injEq,Prod.mk.injEq] at g
        exact ⟨glyph (host u D) b,[],by simp [pivot,show u+1+c=u+D.length from g.1.1]⟩
      | cons x P =>
        obtain ⟨H,_,g⟩ := lead
        rw [List.cons_append,List.cons.injEq] at g
        exact ⟨H,_,by rw [List.cons_append,g.1]⟩

theorem run_heads (p : Run u X Y) (h : Heads u X) : Heads u Y := by
  induction p with
  | nil => exact h
  | cons e _ ih => exact ih (e.heads h)

def Edge (u L : Nat) (X Y : W) := Move u X Y ∧ Y.length ≤ L

abbrev Walk (u L : Nat) := Path (Edge u L)

theorem widen (p : Walk u n X Y) (le : n ≤ m) : Walk u m X Y := by
  induction p with
  | nil => exact .nil
  | cons e _ ih => exact .cons ⟨e.1,e.2.trans le⟩ ih

theorem forget (p : Walk u L X Y) : Run u X Y := by
  induction p with
  | nil => exact .nil
  | cons e _ ih => exact .cons e.1 ih

theorem bound (p : Run u X Y) : ∃ L, X.length ≤ L ∧ Walk u L X Y := by
  induction p with
  | nil => exact ⟨_,le_rfl,.nil⟩
  | @cons X Y Z e _ ih =>
    obtain ⟨l,h,g⟩ := ih
    exact ⟨max X.length l,le_max_left ..,.cons ⟨e,h.trans (le_max_right ..)⟩
      (widen g (le_max_right ..))⟩

theorem prune (pre : Y <+: X) (le : X.length ≤ L) : Walk u L X Y := by
  obtain ⟨V,rfl⟩ := pre
  induction V using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact .nil
  | append_singleton V a ih =>
    rw [← List.append_assoc] at le ⊢
    have h : (Y ++ V).length ≤ L := by simp at le; simp; omega
    exact .cons ⟨by simpa using (Move.act (Op.erase a) : Move u ((Y ++ V) ++ [a]) ((Y ++ V) ++ [])),h⟩
      (ih h)

theorem redo {a : Nat} (hc : c < D.length) (hp : P.length ≤ D.length)
    (rows : forkRows u D P c) (lt : b < a) (pre : P ++ [pivot u D c a] <+: A)
    (le : (D ++ A :: V).length ≤ L)
    (out : (D ++ batch u D c (P ++ [pivot u D c b]) (n+1)).length ≤ L) :
    Walk u L (D ++ A :: V) (D ++ batch u D c (P ++ [pivot u D c b]) (n+1)) := by
  apply (prune (Y:=D ++ [A]) ⟨V,by simp⟩ le).trans
  obtain ⟨t,rfl⟩ := pre
  rw [List.append_assoc,List.singleton_append]
  exact .cons ⟨.act (.cut n hc hp rows lt),out⟩ .nil

theorem earlier {R S : Column} {x y : Nat × Forest} (h : P ++ x :: R = Q ++ y :: S)
    (lt : P.length < Q.length) : P ++ [x] <+: Q := by
  rcases List.append_eq_append_iff.mp h with ⟨t,rfl,e⟩|⟨t,rfl,_⟩
  · cases t with
    | nil => simp at lt
    | cons z t =>
      rw [List.cons_append,List.cons.injEq] at e
      exact ⟨t,by simp [e.1]⟩
  simp at lt

theorem firstRow {a : Nat} : ∃ t G, batch u D c (P ++ [pivot u D c a]) (n+1) =
    (P ++ pivot u D c a :: t) :: G := by
  unfold batch
  obtain ⟨t,G,e⟩ := chunks_start (r:=u+1+c) (b:=D.length-c) (T:=P ++ [pivot u D c a])
    (U:=QB.History.Phys.rest D c (u+1+c) (P ++ [pivot u D c a])) (V:=D.drop (c+1)) (n:=n)
  exact ⟨t,G,by simpa using e⟩

theorem branches (a : Edge u L X Y) (b : Edge u L X Z) : Comparable (Edge u L) Y Z := by
  obtain ⟨a,ly⟩ := a
  obtain ⟨b,lz⟩ := b
  cases a with
  | @act D A V p =>
    generalize he : D ++ [A] = E at b
    cases b with
    | @act D' B W' q =>
      obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp he
      cases p with
      | erase => rw [List.append_nil]; exact .inr (prune (List.prefix_append ..) lz)
      | @cut P R c a i n hc hp hrows lt =>
        generalize he : P ++ pivot u D c a :: R = E at q
        cases q with
        | erase => rw [List.append_nil]; exact .inl (prune (List.prefix_append ..) ly)
        | @cut Q S d a' j m hd hq hrows' lt' =>
          rcases lt_trichotomy P.length Q.length with h|h|h
          · obtain ⟨t,G,e⟩ := firstRow (u:=u) (D:=D) (P:=Q) (c:=d) (a:=j) (n:=m)
            rw [e] at lz ⊢
            exact .inr (redo hc hp hrows lt ((earlier he h).trans (List.prefix_append ..)) lz ly)
          · obtain ⟨rfl,he'⟩ := List.append_inj he h
            obtain ⟨eq,_⟩ := List.cons.inj he'
            have eq' : c=d := by simpa [pivot] using congrArg Prod.fst eq
            subst d
            rcases lt_trichotomy i j with l|rfl|l
            · obtain ⟨t,G,e⟩ := firstRow (u:=u) (D:=D) (P:=P) (c:=c) (a:=j) (n:=m)
              rw [e] at lz ⊢
              exact .inr (redo hc hp hrows l ⟨t,by simp⟩ lz ly)
            · have pre {k l : Nat} (le : k ≤ l) :
                  D ++ batch u D c (P ++ [pivot u D c i]) k <+:
                  D ++ batch u D c (P ++ [pivot u D c i]) l := by
                obtain ⟨t,e⟩ := chunks_prefix (r:=u+1+c) (b:=D.length-c)
                  (T:=P ++ [pivot u D c i]) (U:=QB.History.Phys.rest D c (u+1+c)
                    (P ++ [pivot u D c i])) (V:=D.drop (c+1)) le
                exact ⟨t,by rw [List.append_assoc]; unfold batch; rw [e]⟩
              exact (Nat.le_total (m+1) (n+1)).imp (fun g => prune (pre g) ly) (fun g => prune (pre g) lz)
            · obtain ⟨t,G,e⟩ := firstRow (u:=u) (D:=D) (P:=P) (c:=c) (a:=i) (n:=n)
              rw [e] at ly ⊢
              exact .inl (redo hc hp hrows l ⟨t,by simp⟩ ly lz)
          · obtain ⟨t,G,e⟩ := firstRow (u:=u) (D:=D) (P:=P) (c:=c) (a:=i) (n:=n)
            rw [e] at ly ⊢
            exact .inl (redo hd hq hrows' lt' ((earlier he.symm h).trans (List.prefix_append ..)) ly lz)

end R5KLowerPrice
