import R5TriLowerAnchor

/-! 周期二控制在任意可动块上的闭包。 -/
set_option autoImplicit false
noncomputable section
namespace R5TriLower
open IBLP IBLP.WF030 IBLP.Shift Ordinal
open OrdinalBridge.TbmsLower.Higher.Multi R5KBandsIterate
open R5KPriceRanks.Moving (C val)
variable {t p E : C} {V : Diagram} {G : Next.Root} {k : ℕ}

def wrap (G : Next.Root) : Next.Root where
  body u := G.body u ++ [⟨2,[0,1,u+1,u+(G.body u).length+1],[]⟩]
  nz := by simp
  move := by
    intro u n f l
    have len : (G.body (u+n)).length = (G.body u).length := by rw [←G.move l,List.length_map]
    have h : f (u+(G.body u).length+1) = u+n+(G.body u).length+1 := by rw [l.high _ (by omega)];omega
    simp only [List.map_append,G.move l,len,List.map_cons,List.map_nil,pushLine,l.zero,l.one,l.next,h]

def turn (G : Next.Root) (V : Diagram) := V ++ (wrap G).body V.length

theorem unpack (G : Next.Root) (V : Diagram) : turn G V = (V ++ G.body V.length) ++
    [⟨2,[0,1,V.length+1,(V ++ G.body V.length).length+1],[]⟩] := by
  rw [turn,wrap,List.length_append,List.append_assoc]

def port (path : Path IBLP.D (turn G V)) := TR.socket V (G.body V.length)
  (by rw [unpack] at path; exact (sound030.ofPath (path.trans (Path.append ..))).rows) (G.nz _)

theorem children (path : Path IBLP.D (turn G V)) (i : ℕ) :
    op (turn G V) (i+2) = (port path).rep (i+2) := by
  rw [unpack]
  exact Forest.head_op (.pair _ _) (G.nz _) _ ((unpack G V) ▸ path) i

theorem family (path : Path IBLP.D (turn G V)) (i : ℕ) : Path IBLP.D ((port path).rep i) := by
  match i with
  | 0 => exact Path.ofPrefix List.nil_prefix
  | 1 =>
    rw [Link.rep_next,show (port path).rep 0=[] from rfl,Link.join_empty]
    exact ((unpack G V) ▸ path : Path IBLP.D _).trans (Path.append ..)
  | i+2 => rw [←children];exact path.next _ ((sound030.ofPath path).always _)

theorem socket_rank (path : Path IBLP.D (turn G V)) :
    R (turn G V) = ⨆ i, R ((port path).rep (i+2)) := by
  rw [expand_lim (sound030.ofPath path) (by rw [unpack,lastLine];exact Nat.zero_lt_succ _)]
  simp_rw [children path]

theorem socket_increasing (path : Path IBLP.D (turn G V)) :
    StrictMono (fun i => R ((port path).rep i)) := by
  let f := port path
  have ext (i : ℕ) : f.rep i <+: f.rep (i+1) ∧ (f.rep i).length < (f.rep (i+1)).length := by
    induction i with
    | zero =>
      rw [Link.rep_next,show f.rep 0=[] from rfl,Link.join_empty]
      exact ⟨List.nil_prefix, List.length_pos_iff.mpr (by change V ++ G.body V.length ≠ [];simp [G.nz])⟩
    | succ i ih =>
      rw [Link.rep_next f (i+1),Link.rep_next f i]
      constructor
      · suffices ∀ A B, A <+: B → f.join A <+: f.join B from this _ _ ih.1
        rintro A B ⟨U,rfl⟩
        simp only [Link.join,List.map_append,←List.append_assoc];exact List.prefix_append ..
      rw [Link.size,Link.size f (f.join (f.rep i))]
      rw [←Link.rep_next];exact Nat.add_lt_add_left ih.2 _
  apply strictMono_nat_of_lt_succ
  exact fun i => proper_lt (sound030.ofPath (family path _)) (ext i).1
    (fun h => (ext i).2.ne (congrArg List.length h))

theorem works_wrap (a : Works k G) : Works (k+3) (wrap G) := by
  intro t p E e V v hv path
  change Path IBLP.D (turn G V) at path
  obtain ⟨z,hz⟩ := name ord (hv.trans (under ord p))
  have zp := (inc ord).lt_iff_lt.mp (hz.trans_lt hv)
  obtain ⟨x,xp,f,zx⟩ := e.down.drop zp zp
  have c := hz.symm.trans_lt (inc ord zx)
  have pay (i : ℕ) : R ((port path).rep i) < pos ord x := by
    induction i with
    | zero => change R [] < _;rw [rank_empty];exact bot_le.trans_lt c
    | succ i ih =>
      have q := family path (i+1)
      rw [Link.rep_next] at q ⊢
      rw [show (port path).join ((port path).rep i) = _ from Forest.join_eq _ (G.nz _) _] at q ⊢
      exact decorated a f.down (family path i) ih v c q
  change R (turn G V) < _
  rw [socket_rank path]
  exact (Ordinal.iSup_le fun i => (pay (i+2)).le).trans_lt (inc ord xp)

#print axioms socket_increasing
#print axioms works_wrap
end R5TriLower
