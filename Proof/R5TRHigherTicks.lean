import R5TRHigherWords
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRHigher
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres
noncomputable section
variable {M : Model} {G : Ground M}
open OmegaY.PTO.Gap.SetTree (Term)
namespace Join
variable {L H A U V E : Axis M} {P Q : Pools G} {i j s : M.R}

def left (G : Ground M) (s : M.R) := G.pair (G.numeral G.zero) s
def right (G : Ground M) (s : M.R) := G.pair (G.numeral G.one) s

theorem apart (i j : M.R) : left G i ≠ right G j :=
  fun e => G.ar.succ_ne _ (G.numeral_inj (G.pair_eq e.symm).1)

theorem lhs (H : Axis M) (a : L.has i) : (sum G L H).has (left G i) := .inl ⟨_,a,rfl⟩
theorem rhs (L : Axis M) (a : H.has i) : (sum G L H).has (right G i) := .inr ⟨_,a,rfl⟩
theorem low (H : Axis M) (a : L.has i) (l : L.lt i j) :
    (sum G L H).lt (left G i) (left G j) := .inl ⟨⟨_,a,rfl⟩,.inr ⟨_,_,l,rfl,rfl⟩⟩
theorem high (L : Axis M) (a : H.has i) (b : H.has j) (l : H.lt i j) :
    (sum G L H).lt (right G i) (right G j) := .inr ⟨⟨_,a,rfl⟩,⟨_,b,rfl⟩,_,_,l,rfl,rfl⟩
theorem cross (a : L.has i) (b : H.has j) : (sum G L H).lt (left G i) (right G j) :=
  .inl ⟨⟨_,a,rfl⟩,.inl ⟨_,b,rfl⟩⟩
theorem back (l : (sum G L H).lt (right G i) (left G j)) : False := by
  rcases l with ⟨⟨_,_,e⟩,_⟩|⟨_,⟨_,_,e⟩,_⟩
  · exact apart _ _ e
  exact apart _ _ e.symm
theorem unlow (l : (sum G L H).lt (left G i) (left G j)) : L.lt i j := by
  rcases l with ⟨_,⟨_,_,e⟩|p⟩|⟨⟨_,_,e⟩,_⟩
  · exact (apart _ _ e.symm).elim
  · exact (tagLt G _ _ _ _).mp p
  exact (apart _ _ e.symm).elim

theorem unhigh (l : (sum G L H).lt (right G i) (right G j)) : H.lt i j := by
  rcases l with ⟨⟨_,_,e⟩,_⟩|⟨_,_,p⟩
  · exact (apart _ _ e).elim
  exact (tagLt G _ _ _ _).mp p

end Join
open Join

def tick (G : Ground M) (w : M.R) (b : Bool) := left G (G.pair w (side G b))

def Adj (D : Axis M) (u v : M.R) := D.has u ∧ D.has v ∧ D.lt u v ∧
  ∀ t, D.has t → D.lt t v → t = u ∨ D.lt t u

variable {D A L H : Axis M} {u v q : M.R}

theorem Adj.leftSide (h : Adj L u v) (H : Axis M) : Adj (sum G L H) (left G u) (left G v) := by
  refine ⟨lhs H h.1,lhs H h.2.1,low H h.1 h.2.2.1,?_⟩
  rintro _ (⟨_,a,rfl⟩|⟨_,_,rfl⟩) l
  · exact (h.2.2.2 _ a (unlow l)).imp (congrArg (left G)) (low H a)
  exact (back l).elim

theorem Adj.rightSide (h : Adj H u v) (L : Axis M) : Adj (sum G L H) (right G u) (right G v) := by
  refine ⟨rhs L h.1,rhs L h.2.1,high L h.1 h.2.1 h.2.2.1,?_⟩
  rintro _ (⟨_,a,rfl⟩|⟨_,a,rfl⟩) l
  · exact .inr (cross a h.1)
  exact (h.2.2.2 _ a (unhigh l)).imp (congrArg (right G)) (high L a h.1)

theorem paired (a : A.has q) : Adj (product G A (sides G))
    (G.pair q (side G false)) (G.pair q (side G true)) := by
  refine ⟨⟨_,_,rfl,a,.inl ⟨_,rfl,rfl⟩⟩,⟨_,_,rfl,a,.inr ⟨_,rfl,rfl⟩⟩,
    ⟨_,_,_,_,rfl,rfl,.inr ⟨rfl,cross (L:=point G) (H:=point G) (i:=G.numeral G.zero)
      (j:=G.numeral G.zero) rfl rfl⟩⟩,?_⟩
  rintro _ ⟨i,j,rfl,_,b⟩ ⟨k,l,x,y,h,g,o⟩
  obtain ⟨rfl,rfl⟩ := G.pair_eq h
  obtain ⟨rfl,rfl⟩ := G.pair_eq g
  rcases o with m|⟨rfl,m⟩
  · exact .inr ⟨_,_,_,_,rfl,rfl,.inl m⟩
  rcases b with ⟨_,e,rfl⟩|⟨_,e,rfl⟩
  · rw [show _ = G.numeral G.zero from e]; exact .inl rfl
  rw [show _ = G.numeral G.zero from e] at m
  exact ((pointPaid G).order.irrefl _ rfl (unhigh m)).elim

/-- Exactly a right cut from a real word of a paid segment, tagged with
its path in the finite sum of clocks. There is no such constructor for Rg. -/
inductive IsRight (G : Ground M) : Axis M → M.R → Prop where
  | atWord {L H : Axis M} {w : M.R} (a : (words G (sum G L H)).has w) (b : involves G H w) :
      IsRight G (cuts G L H) (tick G w true)
  | earlier {L : Axis M} {i : M.R} (H : Axis M) (v : IsRight G L i) :
      IsRight G (sum G L H) (left G i)
  | later {H : Axis M} {i : M.R} (L : Axis M) (v : IsRight G H i) :
      IsRight G (sum G L H) (right G i)

theorem IsRight.adj (h : IsRight G D v) : ∃ u, Adj D u v := by
  induction h with
  | @atWord L H w a b =>
    exact ⟨tick G w false,(paired (G:=G) (A:=R5TRClock.filter (words G (sum G L H))
      (involves G H)) ⟨a,b⟩).leftSide (point G)⟩
  | earlier H _ ih => obtain ⟨_,g⟩ := ih; exact ⟨_,g.leftSide H⟩
  | later L _ ih => obtain ⟨_,g⟩ := ih; exact ⟨_,g.rightSide L⟩
end
end R5TRHigher
