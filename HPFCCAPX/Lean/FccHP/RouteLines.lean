module

public import FccHP.RoutePath

/-! Axis segments including both endpoints. -/
@[expose] public section
namespace FccHP.Route
variable {a b c : Site} {m n : ℤ} {A B C : Site → Prop}

namespace Connect

theorem step (adj : Near a b) : Connect a b 1 (fun x => x = a ∨ x = b) := by
  have ne : a ≠ b := by
    intro eq
    rw [eq] at adj
    unfold Near Adj at adj
    rw [sub_self] at adj
    exact (by decide : (0 : Site) ∉ dirs) adj
  refine ⟨fun i => if i = 0 then a else b, by decide,rfl,rfl,?_,?_,?_⟩
  · intro i _ _
    split <;> simp
  · intro i h h'
    rw [show i = 0 by omega]
    exact adj
  · intro i j lo lt hi
    rw [show i=0 by omega,show j=1 by omega]
    exact ne

theorem xline (x y z w : ℤ) (le : x ≤ w) :
    Connect (x,y,z) (w,y,z) (w-x) (fun u => x ≤ u.1 ∧ u.1 ≤ w ∧ u.2.1 = y ∧ u.2.2 = z) := by
  refine ⟨fun i => (x+i,y,z),by omega,by simp,by simp,?_,?_,?_⟩
  · intro i lo hi; dsimp; omega
  · intro i _ _; rw [← add_assoc]; exact xstep _ _ _
  · intro i j lo lt hi; simp; omega

theorem yline (x y z w : ℤ) (le : y ≤ w) :
    Connect (x,y,z) (x,w,z) (w-y) (fun u => u.1 = x ∧ y ≤ u.2.1 ∧ u.2.1 ≤ w ∧ u.2.2 = z) := by
  refine ⟨fun i => (x,y+i,z),by omega,by simp,by simp,?_,?_,?_⟩
  · intro i lo hi; dsimp; omega
  · intro i _ _; rw [← add_assoc]; exact ystep _ _ _
  · intro i j lo lt hi; simp; omega

theorem zline (x y z w : ℤ) (le : z ≤ w) :
    Connect (x,y,z) (x,y,w) (w-z) (fun u => u.1 = x ∧ u.2.1 = y ∧ z ≤ u.2.2 ∧ u.2.2 ≤ w) := by
  refine ⟨fun i => (x,y,z+i),by omega,by simp,by simp,?_,?_,?_⟩
  · intro i lo hi; dsimp; omega
  · intro i _ _; rw [← add_assoc]; exact zstep _ _ _
  · intro i j lo lt hi; simp; omega

end Connect
end FccHP.Route
