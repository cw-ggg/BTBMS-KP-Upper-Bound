import R5AdmissibleSemanticsTruth

/-! 低型量词翻译为 ∃y (y∈S ∧ ...)，S 由固定参数列给出。
沿内部解析树作集合归纳，两张满足表的载体可以不同。 -/
namespace R5AdmissibleSemantics
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth
variable {U : Type} {V : Relation U} {a b c d e f i j m n p q r s t u v w x y z : U}
  (H : Core V)

def Guarded (V : Relation U) (b p a c : U) :=
  ∀f, Mem V f b → ∀n q, Node V f n 4 q →
    ∃m pair guard body atom slot S, Node V q m 3 pair ∧ Graph.Pair V pair guard body ∧
      Node V guard m 1 atom ∧ Graph.Pair V atom n slot ∧ Graph.Entry V p slot S ∧
      Sub V S a ∧ Sub V S c

theorem flip_guard (h : Guarded V b p a c) : Guarded V b p c a := by
  intro f l n q k
  obtain ⟨m,y,g,r,u,j,S,h₁,h₂,h₃,h₄,h₅,l₁,l₂⟩ := h f l n q k
  exact ⟨m,y,g,r,u,j,S,h₁,h₂,h₃,h₄,h₅,l₂,l₁⟩

theorem app_sub (k : Val.Append V v x w) : Sub V v w := by
  obtain ⟨_,_,_,_,s⟩ := k
  exact fun _ h => (s _).mpr (.inl h)

theorem app_mem (h : RowTest V a d t) (k : RowTest V c e s)
    (l : Mem V v e) (r : Mem V x c) (m : Mem V w d) (ap : Val.Append V v x w) : Mem V w e := by
  obtain ⟨n,fin,len,_⟩ := (h.1.1 _).mp m
  obtain ⟨_,_,_,rng⟩ := (k.1.1 _).mp l
  obtain ⟨_,_,_,_,adj⟩ := ap
  refine (k.1.1 _).mpr ⟨n,fin,len,?_⟩
  rintro i y ⟨z,u,p⟩
  rcases (adj _).mp u with u|u
  · exact rng _ _ ⟨z,u,p⟩
  obtain ⟨_,rfl⟩ := p.injective u
  exact r

include H

theorem at_node {k : ℕ} (h : RowTest V a d t) (node : Node V f n k p)
    (ans : Graph.Entry V t f v) : At V a d t p v k := by
  obtain ⟨m,ok⟩ := h.admits ans
  have eq : m=n := by
    obtain ⟨_,ar⟩ := ok.2.2.1
    obtain ⟨_,_,l,_⟩ := node
    exact (ar.injective l).1
  subst m
  exact (kp_eval_iff H node).mp ((h.2.2 _ _ _ ok).mp ans)

theorem witness_in (h : RowTest V a d t) (l : Mem V f b) (g : Guarded V b p a c)
    (node : Node V f n 4 q) (len : Graph.OnDomain V v n) (sub : Sub V p v)
    (ap : Val.Append V v x w) (ans : Graph.Entry V t q w) : Mem V x c := by
  obtain ⟨m,y,G,r,u,j,S,h₁,h₂,h₃,h₄,h₅,_,l₂⟩ := g f l n q node
  have ct : Conj V t y w := at_node H h h₁ ans
  have e := ((conj_iff h₂).mp ct).1
  have atW : Atom V true u w := at_node H h h₃ e
  obtain ⟨_,_,k,_⟩ := h.admits e
  have nx : Graph.Entry V w n x := (ap.kp_entry H len).mpr (.inr ⟨rfl,rfl⟩)
  have sj : Graph.Entry V w j S := (ap.kp_entry H len).mpr (.inl (sub.move h₅))
  exact l₂ _ ((atom_iff true h₄ k nx sj).mp atW)

def MatchTables (V : Relation U) (d e t s p f : U) :=
  ∀v, Mem V v d → Mem V v e → Sub V p v → (Graph.Entry V t f v ↔ Graph.Entry V s f v)

omit H in
theorem rev (h : MatchTables V d e t s p f) : MatchTables V e d s t p f :=
  fun v m l u => (h v l m u).symm

/-- 对否定反用对子式的归纳假设。量词见证的落点由首个合取项决定。 -/
theorem transfer (h : RowTest V a d t) (k : RowTest V c e s) (g : Guarded V b p a c)
    (good : Good V b f) (l : Mem V f b)
    (four : ∀u, Mem V u b → Parse.Descent.Path V 4 f u → MatchTables V d e t s p u)
    (six : ∀u, Mem V u b → Parse.Descent.Path V 6 f u → MatchTables V d e t s p u)
    (m : Mem V v d) (j : Mem V v e) (u : Sub V p v) (ans : Graph.Entry V t f v) :
    Graph.Entry V s f v := by
  obtain ⟨n,ad⟩ := h.admits ans
  obtain ⟨q,r⟩ := (h.2.2 _ _ _ ad).mp ans
  refine (k.2.2 _ _ _ ⟨j,ad.2⟩).mpr ⟨q,?_⟩
  rcases r with z|z|⟨N,w⟩|⟨N,x,y,P,L,R⟩|⟨N,x,w,_,mw,ap,W⟩
  · exact .inl z
  · exact .inr (.inl z)
  · have child : Child V b n q := good.kp_args H N
    exact .inr (.inr (.inl ⟨N,fun z => w ((four _ child.1
      (N.down (i:=0) rfl) v m j u).mpr z)⟩))
  · have fork : Fork V b n q := good.kp_args H N
    obtain ⟨_,_,Q,i₀,j₀⟩ := fork
    obtain ⟨rfl,rfl⟩ := P.injective Q
    exact .inr (.inr (.inr (.inl ⟨N,_,_,P,
      (six _ i₀.1 (N.down (i:=2) (Parse.Descent.below (k:=0) P (.inl rfl) rfl)) v m j u).mp L,
      (six _ j₀.1 (N.down (i:=2) (Parse.Descent.below (k:=0) P (.inr rfl) rfl)) v m j u).mp R⟩)))
  have quant : Quant V b n q := good.kp_args H N
  obtain ⟨_,_,z,_⟩ := quant
  have mx := witness_in H h l g N ad.2.1 u ap W
  have me := app_mem h k j mx mw ap
  have sub : Sub V p w := fun z h => app_sub ap z (u _ h)
  exact .inr (.inr (.inr (.inr ⟨N,x,w,mx,me,ap,(four _ z (N.down (i:=0) rfl) w mw me sub).mp W⟩)))

theorem guarded_agreement (h : RowTest V a d t) (k : RowTest V c e s)
    (g : Guarded V b p a c) (tree : Tree V b) (l : Mem V f b) : MatchTables V d e t s p f := by
  have test : Def V {id} (fun z => Mem V z b → MatchTables V d e t s p z) := by
    unfold MatchTables GapStudy.Separation.Sub;kp_form
    all_goals first | exact ident.fst id | exact (Term.snd _ id).fst id
  refine H.descend test ?_ f l
  intro z four six m v i j sub
  exact ⟨transfer H h k g (tree z m) m (fun _ q r => four _ r q)
    (fun _ q r => six _ r q) i j sub,
    transfer H k h (flip_guard g) (tree z m) m (fun _ q r => rev (four _ r q))
    (fun _ q r => rev (six _ r q)) j i sub⟩

end R5AdmissibleSemantics
