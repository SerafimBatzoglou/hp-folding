module

public import SquareHP.Lift
public import SquareHP.Joins

/-! Each arm has at most one degree-two site in a contact component.
    In particular the visits used in the guard count are distinct. -/
@[expose] public section
namespace SquareHP
open SimpleGraph SimpleGraph.Walk
variable {w : Word} {n k : ℕ}

namespace Arms
variable (A : Arms w n) (f : Fold w)

def Across := ∀ i j : HPos w, f.graph.Adj i j → A.label i.val ≠ A.label j.val

theorem lift_simple (tail : Tailed w) (split : SplitAt w k) (cap : Capped w)
    (priv : PrivateP w) (across : A.Across f) {i j : HPos w}
    (p : f.graph.Walk i j) (simple : p.IsPath) (first : f.Full i) (last : f.Full j) :
    ∃ a b, ∃ q : (A.incidence f tail).Walk
      (A.port f (A.label i.val) a) (A.port f (A.label j.val) b),
      q.IsPath ∧ q.edges = p.support.map (A.visit f) := by
  obtain ⟨a,b,q,h⟩ := A.lift_path f tail split cap priv p simple first last
  refine ⟨a,b,q,?_,h⟩
  rw [(A.forest f tail).isPath_iff_isChain,h]
  apply List.isChain_map_of_isChain _ _ p.isChain_adj_support
  intro u v t e
  exact across u v t (A.bar_injective f tail e)

theorem unique_visit (tail : Tailed w) (split : SplitAt w k) (cap : Capped w)
    (priv : PrivateP w) (across : A.Across f) {i j : HPos w} (first : f.Full i)
    (last : f.Full j) (arm : A.label i.val = A.label j.val)
    (same : f.graph.connectedComponentMk i = f.graph.connectedComponentMk j) : i = j := by
  obtain ⟨p,h⟩ := (ConnectedComponent.exact same).exists_isPath
  obtain ⟨_,_,q,path,eq⟩ := A.lift_simple f tail split cap priv across p h first last
  have distinct := path.isTrail.edges_nodup
  rw [eq] at distinct
  cases p with
  | nil => rfl
  | @cons i v j e p =>
    rw [support_cons,List.map_cons,List.nodup_cons] at distinct
    exact False.elim (distinct.1 (List.mem_map.mpr
      ⟨j,p.end_mem_support,congrArg (A.bar f) arm.symm⟩))

end Arms

namespace Rails.Size.Program
variable {s : Size} (B : s.Program) (f : Fold B.schedule.tape.word)

theorem across : B.arms.Across f := by
  intro i j adj
  obtain ⟨p,rfl⟩ := (Mark.site_bijective B.schedule.tape).2 i
  obtain ⟨q,rfl⟩ := (Mark.site_bijective B.schedule.tape).2 j
  rw [B.arm_site,B.arm_site]
  intro e
  have h := Mark.across B.schedule.tape f adj
  rw [e] at h
  omega

theorem only_visit {i j : HPos B.schedule.tape.word}
    (hi : f.Full i) (hj : f.Full j) (arm : B.arms.label i.val = B.arms.label j.val)
    (same : f.graph.connectedComponentMk i = f.graph.connectedComponentMk j) : i = j :=
  B.arms.unique_visit f B.tailed B.schedule.tape.split B.schedule.tape.capped
    B.schedule.tape.privateP (B.across f) hi hj arm same

end Rails.Size.Program
end SquareHP
