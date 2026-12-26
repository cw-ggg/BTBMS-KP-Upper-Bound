import R5TRCursorColour
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
namespace R5TRCursor
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRHigher R5TRBooks
open R5TRAssembly R5TRHigher.Join
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {X : Type} {Γ : Ctx M X}
variable {L H A : Axis M} {u c : M.R}

abbrev alphabet (G : Ground M) (A : Axis M) := sum G (point G) A

theorem least (G : Ground M) (A : Axis M) (x : M.R) (h : (alphabet G A).has x) :
    ¬ (alphabet G A).lt x (stop G) := by
  rcases h with ⟨_,e,rfl⟩|⟨_,_,rfl⟩
  · exact fun l => (unlow l).1 rfl
  exact fun l => back l

theorem tabulate (G : Ground M) (v : M.N → M.R)
    (h : ∀ {Y : Type} {Δ : Ctx M Y} {i : Y → M.N}, Local.Num Δ i → Real Δ (fun z => v (i z))) :
    ∃ w, ∀ j, G.col w j = v j := by
  obtain ⟨w,p⟩ := G.of_bits (P:=fun i j => M.lower j (v i)) (fun i j => (num j).mem (h (num i)))
  exact ⟨w,fun j => M.real_ext (p j)⟩

def blank (G : Ground M) := (tabulate G (fun _ => stop G) (fun _ => Real.const _)).choose

theorem blankAt (G : Ground M) (j : M.N) : G.col (blank G) j = stop G :=
  (tabulate G (fun _ => stop G) (fun _ => Real.const _)).choose_spec j

theorem emptyWord (G : Ground M) (A : Axis M) : (words G A).has (blank G) := by
  refine ⟨fun i => ?_,fun i j _ => ?_,G.zero,blankAt _ _⟩
  · rw [blankAt]; exact .inl ⟨_,rfl,rfl⟩
  rw [blankAt,blankAt]; exact fun l => (unlow l).1 rfl

def Fresh (G : Ground M) (H : Axis M) (w : M.R) := ∃ b, H.has b ∧ G.col w G.zero = right G (right G b)

theorem extend (d : (alphabet G (sum G L H)).Defined) (h : (words G (sum G L H)).has u)
    (m : (sum G L H).has c) (v : Fresh G H u ∨ ∃ b, H.has b ∧ c = right G b) :
    ∃ w, (words G (sum G L H)).has w ∧ Fresh G H w ∧
      Push G (alphabet G (sum G L H)) (stop G) u (right G c) w := by
  let A := sum G L H
  have mv := rhs (G:=G) (point G) m
  obtain ⟨j,b⟩ := h.2.2
  obtain ⟨i,t,p⟩ := leastNumber G (P:=fun i => (alphabet G A).lt (G.col u i) (right G c))
    ((G.col_def (Real.const u) (num (numId M))).binary (Real.const _) d.lt)
    ⟨j,by rw [b]; exact cross (show (point G).has (G.numeral G.zero) from rfl) m⟩
  classical
  obtain ⟨w,r⟩ := tabulate G (fun k => if M.pred lessIndex k i then G.col u k else
      if k = i then right G c else stop G)
    (fun k => branch (k.lt (Local.Num.const _)) (G.col_def (Real.const _) k)
      (branch (k.eq (Local.Num.const _)) (Real.const _) (Real.const _)))
  have pre : Words.same G u w i := fun k l => by rw [r,if_pos l]
  have now : G.col w i = right G c := by rw [r,if_neg (G.ar.linear.irrefl _),if_pos rfl]
  have post (k) (l : M.pred lessIndex i k) : G.col w k = stop G := by
    rw [r,if_neg (fun e => G.ar.linear.irrefl _ (G.ar.linear.trans _ _ _ l e)),
      if_neg (fun e => G.ar.linear.irrefl _ (e ▸ l))]
  have mem (k) : (alphabet G A).has (G.col w k) := by
    rcases Words.triN G k i with l|rfl|l
    · rw [←pre _ l]; exact h.1 _
    · rw [now]; exact mv
    rw [post _ l]; exact .inl ⟨_,rfl,rfl⟩
  refine ⟨w,⟨mem,?_,G.succ i,post _ (G.ar.lt_succ _)⟩,?_,i,⟨pre,by rwa [now]⟩,now,post⟩
  · intro a b l
    rcases Words.triN G b i with q|rfl|q
    · rw [←pre _ q,←pre _ (G.ar.linear.trans _ _ _ l q)]
      exact h.2.1 _ _ l
    · rw [now,←pre _ l]; exact p _ l
    rw [post _ q]; exact least _ _ _ (mem a)
  rcases Words.triN G G.zero i with l|eq|l
  · rcases v with ⟨k,a,e⟩|⟨k,a,rfl⟩
    · exact ⟨_,a,(pre _ l).symm.trans e⟩
    rcases h.1 G.zero with ⟨_,e,z⟩|⟨_,⟨_,e,z⟩|⟨_,e,z⟩,q⟩
    · exact (p _ l (by rw [←z]; exact cross e m)).elim
    · exact (p _ l (by rw [←q,←z]; exact high _ (lhs _ e) m (cross e a))).elim
    exact ⟨_,e,by rw [←pre _ l,←q,←z]; rfl⟩
  · subst i
    rcases v with ⟨k,a,e⟩|⟨k,a,rfl⟩
    · rw [e] at t
      rcases m with ⟨_,_,rfl⟩|⟨_,v,rfl⟩
      · exact (back (unhigh t)).elim
      exact ⟨_,v,now⟩
    exact ⟨_,a,now⟩
  exact (G.ar.zero _ l).elim
end
end R5TRCursor
