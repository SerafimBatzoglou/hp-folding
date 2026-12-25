module
public import TriAPX.Register

/-! A difference of two face potentials certifies enclosure. Off a
proposed boundary the two currents need only agree with each other. -/
@[expose] public section
namespace TriAPX.Flow
open Finset

variable {F G : Flow} {X : Finset Site} {z : Site}

theorem equal_jumps (eq : ∀ t, F.val z t = G.val z t) (i j : Ray) :
    F.face z i - G.face z i = F.face z j - G.face z j := by
  apply ray_constant (a := fun k => F.face z k - G.face z k) _ i j
  intro k
  have p := F.jump z k
  rw [eq] at p
  have q := G.jump z k
  omega

theorem enclose_difference {a b : Site} {r s : ℕ} (p : F.Confined a r)
    (q : G.Confined b s) (off : ∀ x ∉ X, ∀ t, F.val x t = G.val x t)
    {i : Ray} (diff : F.face z i ≠ G.face z i) : Enclosed X z := by
  classical
  let U := (square a r ∪ square b s).filter fun x => ∃ k, F.face x k ≠ G.face x k
  have mem {x : Site} {j : Ray} (d : F.face x j ≠ G.face x j) : x ∈ U := by
    refine mem_filter.mpr ⟨?_,j,d⟩
    by_contra no
    have l : x ∉ square a r := fun hx => no (mem_union_left _ hx)
    have h : x ∉ square b s := fun hx => no (mem_union_right _ hx)
    exact d ((p.out l j).trans (q.out h j).symm)
  refine ⟨U,mem diff,?_⟩
  intro x hx outside y step
  obtain ⟨j,d⟩ := (mem_filter.mp hx).2
  obtain ⟨k,rfl⟩ := step.ray
  have e := equal_jumps (off x outside) j k
  rw [F.transport x k,G.transport x k] at e
  exact mem (j := before (opp k)) (by omega)

end TriAPX.Flow
