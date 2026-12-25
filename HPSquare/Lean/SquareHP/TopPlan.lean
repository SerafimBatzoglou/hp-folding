module

public import SquareHP.TrainClear

/-! Uniform rendering, in a local eastward coordinate, of the top
    objects in word order. Only the tokens need replacement radii. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
open Draw
variable {A : Instance} (P : A.Assignment) {i g : ℕ}

def topPlan (i : ℕ) := if i ∈ A.stock.T then A.render i (P.label i) else A.plan

theorem plan_size (i : ℕ) : (P.topPlan i).size = A.s := by
  unfold topPlan
  split <;> rfl

theorem top_scaled (i : ℕ) : (P.topPlan i).Scaled := by
  unfold topPlan
  split
  next m => exact A.render_scaled i (P.destination m)
  exact A.scaled

theorem top_valid (h : i ∈ A.objects) (b : g < A.stock.len i) :
    A.start i+g < (P.topPlan i).size.groups := by
  rw [P.plan_size]
  exact A.catalog.valid (Strip.Inventory.small_mem h) b

theorem top_rad (h : i ∈ A.objects) (b : g < A.stock.len i) :
    ((P.topPlan i).z 10 (A.start i+g):ℤ) = A.stock.rad (P.label i) g := by
  unfold topPlan
  split
  next m =>
    obtain ⟨t,r⟩ := P.token_data m
    have lab : P.label i ∈ A.stock.T := P.destination m
    rw [A.render_rad i lab g (by omega),r]
  next no =>
    rw [P.cover_label (A.object_cover h no)]
    exact A.at_piece (Strip.Inventory.small_mem h) b

theorem top_joint (h : i ∈ A.objects) (b : g+1 < A.stock.len i) :
    (P.topPlan i).internal (A.start i+g) := by
  unfold topPlan
  split
  next m =>
    have := A.token_len m
    exact A.render_joint i (P.destination m) _ (by omega)
  exact A.printed.movement i (Strip.Inventory.small_mem h) _ b

theorem top_center (h : i ∈ A.objects) (b : g < A.stock.len i) :
    (P.topPlan i).centerX 10 (A.start i+g) = (P.topPlan i).centerX 10 (A.start i) -
      A.stock.rad (P.label i) 0 + Strip.extent (A.stock.rad (P.label i)) g +
      A.stock.rad (P.label i) g + g*A.s.extraStep := by
  rw [← P.plan_size i]
  exact (P.topPlan i).piece_coordinates (P.top_valid h b) _
    (fun _ e => P.top_rad h (by omega)) (fun _ e => P.top_joint h (by omega))

def finalGroup (A : Instance) (i : ℕ) := A.start i+(A.stock.len i-1)

theorem top_ribbon (h : i ∈ A.objects) :
    (P.topPlan i).Draws 10 ((P.topPlan i).startRank 10 (A.start i))
      ((P.topPlan i).endRank 10 (finalGroup A i)) := by
  have l : A.start i ≤ finalGroup A i := Nat.le_add_right _ _
  apply (P.topPlan i).mobile_ribbon (P.top_scaled i) l
  intro j lo hi
  unfold finalGroup at hi
  have e := P.top_joint h (g := j-A.start i) (by omega)
  rw [Nat.add_sub_of_le lo] at e
  rw [e,P.plan_size]
  have := A.s.big
  omega

end SquareHP.Rails.Instance.Assignment
