import R5TRExtraBodyLift
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRExtraBody
open R5TRNeighbors
open R5TRLastWord (trunk)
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
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {D : Frozen G}
  {W : Window G} {F : M.F} {p q x y : M.R} {n : ℕ} {i a H b J j l r k s t d z : M.N}
open R5TRLastWord (Reads)
open R5TRPropagate (limit Table entry)
open R5TRAssembly.Request (allSlots)
open R5TRClosed (physicalAddr record)
open R5TRClosedKeys (trunkLow countLow childLow)
open R5TRTerminal (Read Body Children selected good)
open R5TRSibling (AtName dictionary firstKey Chain)
open R5TRBooks (col domainAt graphAt)
open R5TRMixed (rootAt oldIndex currentIff)
open OmegaY.PTO.Gap.SetTree (Term)
variable {facts : Facts M} {u v w e τ γ : M.R} {X : Type} {Γ : Ctx M X}
  {A : Axis M} {L U : M.N} {V tag : M.R}
open R5TRExtraStart (Gate)
open R5TRExtraStart.Port.R5TRAssembly (Start Span)
open R5TRExtraStart.Port.R5TRJoined (Actual)
open R5TRExtraStart.Port.R5TRMixed (Occurs Alias group keys same domain restore aliasLow
  prior oldRead Earlier PaidClosed paidOfRoots rows cleared Roots)
open R5TRMixed (parts partsLow)
variable {T : Start f facts} {ρ : Span T} {b₀ : M.R}
local notation "Q" => allSlots G q
local notation "σ" => G.pair Q τ
local notation "H₀" => trunk R (f.p.stateAt s) a
local notation "B₀" => physicalAddr R a (root R a H₀ i)
local notation "D₀" => dictionary T.W f facts
local notation "P₀" => R5TRExtraStart.bottom T Q τ
/-- 取出 Gate 的真实底表。无须把筛后的 F 当作全图。 -/
theorem existsSheet (T : Start f facts) : ∃ S : Sheet f facts, S.W = T.W ∧ S.F = T.F := by
  obtain ⟨B,ok,c,sub,h⟩ := T.writes
  refine ⟨⟨T.w,T.W,T.F,B,c,fun u v => sub _ u _ v,?_⟩,rfl,rfl⟩
  intro s L U V b n E C d m e eq k z
  exact (h _ k _ _ _ _ _).mpr ⟨z,by rw [eq]; exact ((h _ m _ _ _ _ _).mp e).2⟩

/-- 真正的筛后全槽申请行在物理地址上恰包含全部直接回母。 -/
theorem bottomRange (tok : G.edge (tokens T.W T.F) Q τ) :
    (∃ j e, (P₀).has (name G s b j e)) ↔
      ∃ i a d, G.col (G.col q i) G.zero = mother G s a d ∧ Link R (f.p.stateAt s) b a := by
  obtain ⟨S,ws,fs⟩ := existsSheet T
  have sig : G.edge (tokens S.W S.F) Q τ := by rw [ws,fs]; exact tok
  rw [←exactRange (T:=S) sig,poolAt sig]
  refine exists_congr fun j => exists_congr fun e => ?_
  rw [R5TRExtraStart.bottomAt,row,fs]

/-- 本表上的任意首切实项都读到本次印记。 -/
theorem terminalRead (h : (P₀).has y) :
    ∃ w, Reads f (D₀) (firstKey f y) w ∧ G.col w (R.S R.zero) = R5TRLastWord.named G (stamp G σ) := by
  obtain ⟨z,w⟩ := (R5TRExtraStart.bottomAt ..).mp h
  have c := R5TRExtraStart.back T.writes
  obtain ⟨_,_,e,b⟩ := c.first facts z ⟨stamped T.W _,w⟩
  obtain ⟨y,r⟩ := R5TRLastWord.readExists (D₀) h.1.1 (program pr_skip R (col f y))
  exact ⟨_,r,c.namedAt facts h.1.1 r e b⟩

/-- 同层直接回返用实际签名和实际负载。Fork 只记录复制关系。 -/
theorem current (tok : G.edge (tokens T.W T.F) Q τ) (hit : Occurs T q x p s a i)
    (cur : Current G (price G x)) : ∃ y, (P₀).has y ∧ Alias T q τ x y ∧
      ¬ Registered f (G.col y G.zero) ∧ ∃ w, Reads f (D₀) (firstKey f y) w ∧
        G.col w (R.S R.zero) = R5TRLastWord.named G (stamp G σ) := by
  obtain ⟨z,eq,l,key⟩ := id hit
  have lk := (currentIff f facts rfl l key).mp cur
  obtain ⟨lt,hi⟩ := R5TRMixed.within facts ((laws R facts _ _ _ i).1 l).1
  have extra : R5TRLater.Proposal.Extra f s a B₀ p σ := by
    refine ⟨q,τ,z,rfl,eq,?_⟩
    simp only [physicalAddr,R.right_pair,R.left_pair]
    exact ⟨trivial,lt,hi,lk⟩
  obtain ⟨d,g,gr⟩ := R5TRExtraStart.issue facts T.writes tok eq lk
  let y := name G s B₀ (limit R (body R a H₀ i)) d
  have e : G.col y G.zero = mother G s B₀ d := aliasMother ..
  have mem : (P₀).has y := (R5TRExtraStart.bottomAt ..).mpr
    ⟨⟨_,_,_,_,rfl,(rootAt (f:=f) facts s a l).1⟩,by rw [e]; exact g⟩
  have fork : R5TRSibling.Fork f σ (mother G s a p) (G.col y G.zero) := by
    rw [e]
    obtain ⟨_,_,_,_,_,_,u,v,pref,t,st,_⟩ := gr
    refine ⟨_,_,_,_,_,_,u,v,pref,t,st,?_⟩
    obtain ⟨rfl,rfl,rfl⟩ := motherInj u
    rw [←(motherInj v).2.1]; exact extra
  exact ⟨y,mem,⟨s,a,i,p,d,hit,e,.inl fork⟩,R5TRSibling.notRegistered facts fork,terminalRead mem⟩

theorem compareBottom (d : Actual T) (l : (P₀).has x) (k : (P₀).has y)
    (r : Reads f (D₀) (firstKey f x) u) (t : Reads f (D₀) (firstKey f y) v) :
    (P₀).lt x y ↔ (D₀).Lt u v := by
  have eq (z) : R5TRBooks.pos f (R5TRPropagate.event G G.zero false) z = program pr_skip R (col f z) := by
    rw [R5TRBooks.finitePos,Ground.zero,f.p.zero,R5TRPropagate.starts R facts]
  change R5TRBooks.Less f T.cmp (R5TRPropagate.event G G.zero false) x y ↔ _
  unfold R5TRExtraStart.Port.R5TRAssembly.Start.cmp
  rw [d.tail]
  refine (R5TRExtraStart.atCut facts T.writes l.1.1 k.1.1 _).trans ?_
  rw [R5TRBooks.Less,eq,eq]
  exact R5TRExtraOrder.edge facts r t

theorem onRow (v : Chosen G T.P ρ.mothers q) (tok : G.edge (tokens T.W T.F) Q τ)
    (h : Alias T q τ x y) (k : (P₀).has y) :
    ∃ w, Reads f (D₀) (firstKey f y) w ∧ R5TRRestore.Aligned R T.D (stamp G σ) x w := by
  obtain ⟨w,r,_⟩ := terminalRead k
  obtain ⟨st,edge⟩ := (R5TRExtraStart.bottomAt ..).mp k
  obtain ⟨_,_,_,_,l,e⟩ := R5TRExtraStart.Port.R5TRRegistration.chartRegistered T.writes (stamped _ _) edge
  exact ⟨_,r,restore v tok h st ⟨_,_,_,_,e,l.chain⟩ r⟩

def fresh (d : Actual T) (v : Chosen G T.P ρ.mothers q) (tok : G.edge (tokens T.W T.F) Q τ)
    (cur : Current G b₀) : Read G (group T q b₀) (P₀) where
  graph := R5TRBooks.graph G (aliasLow T q τ)
  total := by
    intro x h
    obtain ⟨_,_,_,_,e⟩ := domain.mp h.1
    obtain ⟨_,mem,r,_⟩ := current tok e ((same h).symm ▸ cur)
    exact ⟨_,mem,(graphAt G (aliasLow T q τ) _ _).mpr r⟩
  strict := by
    rintro x y u t l r ⟨_,diff⟩ a b g h
    obtain ⟨_,read,w⟩ := onRow v tok ((graphAt G (aliasLow T q τ) _ _).mp g) a
    obtain ⟨_,read',w'⟩ := onRow v tok ((graphAt G (aliasLow T q τ) _ _).mp h) b
    obtain ⟨_,_,win⟩ := R5TRRestore.wins (D:=T.D) (f:=f) l.1.1 ((same l).trans (same r).symm) diff
      (stamped T.W _) w w'
    exact (compareBottom d a b read read').mpr ⟨_,win⟩
end
end R5TRExtraBody
