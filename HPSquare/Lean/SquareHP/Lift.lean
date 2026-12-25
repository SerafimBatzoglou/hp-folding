module

public import SquareHP.Incidence

/-! A contact path joining two degree-two sites induces an incidence walk
    using exactly the corresponding sequence of arms, endpoints included. -/
@[expose] public section
namespace SquareHP
open SimpleGraph SimpleGraph.Walk
variable {w : Word} {n : ℕ} {k : ℕ}

def Fold.Full (f : Fold w) (i : HPos w) := (f.mates i.val).card = 2

namespace Fold
variable (f : Fold w) {i j u : HPos w}

theorem next_full (cap : Capped w) (p : f.graph.Walk i j) (e : f.graph.Adj u i)
    (fresh : u ∉ p.support) (last : f.Full j) : f.Full i := by
  cases p with
  | nil => exact last
  | @cons _ t _ g p =>
    have ne : u ≠ t := by
      rintro rfl
      exact fresh (by rw [support_cons]; exact List.mem_cons_of_mem _ p.start_mem_support)
    have two : 1 < (f.mates i.val).card := Finset.one_lt_card.mpr
      ⟨u.val,e.symm,t.val,g,fun eq => ne (Subtype.ext eq)⟩
    have := f.degree_le cap i.property
    unfold Full
    omega

theorem switch (split : SplitAt w k) (cap : Capped w) (priv : PrivateP w)
    (tail : Tailed w) (a : f.graph.Adj u i) (b : f.graph.Adj i j)
    (ne : u ≠ j) (du : f.Full u) (dj : f.Full j) :
    (!f.page u.val i.val) = f.page i.val j.val := by
  have neq : u.val ≠ j.val := fun e => ne (Subtype.ext e)
  have a' : u.val ∈ f.mates i.val := a.symm
  have b' : j.val ∈ f.mates i.val := b
  have h := (f.sides (cap i.val i.property) a' b' neq).mpr
    (f.straight split cap priv i.property a' b' neq du dj)
  rw [f.page_swap tail u.property a]
  simp [page,h]

end Fold

namespace Arms
variable (A : Arms w n) (f : Fold w) (tail : Tailed w)
  {i j : HPos w}

def visit (a : HPos w) := A.bar f (A.label a.val)

theorem travel (r : Fin n) (b : Bool) :
    (A.incidence f tail).Adj (A.port f r b) (A.port f r (!b)) := by
  refine ⟨r,?_⟩
  cases b
  · rfl
  · exact Sym2.eq_swap

theorem ticket (r : Fin n) (b : Bool) :
    s(A.port f r b, A.port f r (!b)) = A.bar f r := by
  cases b
  · rfl
  · exact Sym2.eq_swap

theorem follow (split : SplitAt w k) (cap : Capped w) (priv : PrivateP w)
    (p : f.graph.Walk i j) (simple : p.IsPath) (last : f.Full j)
    {u : HPos w} (a : f.graph.Adj u i) (fresh : u ∉ p.support) (du : f.Full u) :
    ∃ b, ∃ q : (A.incidence f tail).Walk
      (A.port f (A.label i.val) (f.page u.val i.val)) (A.port f (A.label j.val) b),
      q.edges = p.support.map (A.visit f) := by
  induction p generalizing u with
  | @nil i =>
    refine ⟨_,.cons (A.travel f tail (A.label i.val) (f.page u.val i.val)) .nil,?_⟩
    rw [edges_cons,A.ticket]
    rfl
  | @cons i v j g p ih =>
    have di := f.next_full cap (.cons g p) a fresh last
    obtain ⟨sp,r⟩ := (cons_isPath_iff g p).mp simple
    have dv := f.next_full cap p g r last
    have ne : u ≠ v := by
      rintro rfl
      exact fresh (by rw [support_cons]; exact List.mem_cons_of_mem _ p.start_mem_support)
    have side := f.switch split cap priv tail a g ne du dv
    obtain ⟨b,q,eq⟩ := ih sp last g r di
    have t := A.travel f tail (A.label i.val) (f.page u.val i.val)
    have move : A.port f (A.label i.val) (!f.page u.val i.val) =
        A.port f (A.label v.val) (f.page i.val v.val) := by
      rw [side]; exact A.contact f i.property g
    rw [move] at t
    refine ⟨b,.cons t q,?_⟩
    rw [edges_cons,eq,support_cons,List.map_cons]
    congr 1
    rw [← move,A.ticket]
    rfl

theorem lift_path (split : SplitAt w k) (cap : Capped w) (priv : PrivateP w)
    (p : f.graph.Walk i j) (simple : p.IsPath) (first : f.Full i) (last : f.Full j) :
    ∃ a b, ∃ q : (A.incidence f tail).Walk
      (A.port f (A.label i.val) a) (A.port f (A.label j.val) b),
      q.edges = p.support.map (A.visit f) := by
  cases p with
  | @nil i =>
    refine ⟨false,true,.cons (A.travel f tail (A.label i.val) false) .nil,?_⟩
    rfl
  | @cons i v j g p =>
    obtain ⟨sp,r⟩ := (cons_isPath_iff g p).mp simple
    obtain ⟨b,q,eq⟩ := A.follow f tail split cap priv p sp last g r first
    have t := A.travel f tail (A.label i.val) (!f.page i.val v.val)
    have move := A.contact f i.property (show v.val ∈ f.mates i.val from g)
    rw [Bool.not_not,move] at t
    refine ⟨_,b,.cons t q,?_⟩
    rw [edges_cons,eq,support_cons,List.map_cons]
    congr 1
    rw [← move]
    simpa only [Bool.not_not,visit] using A.ticket f (A.label i.val) (!f.page i.val v.val)

end Arms
end SquareHP
