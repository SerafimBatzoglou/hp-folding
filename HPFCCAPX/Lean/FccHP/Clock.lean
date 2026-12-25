module

public import FccHP.Travel

/-! A height function for alternating paths on either face. It advances
one unit on a normal black-to-white step and loses one unit on a lateral
black-to-white step. -/
@[expose] public section
namespace FccHP.Fold.Panel

variable {w : Word} {f : Fold w} {N n i : ℕ} {z j : ℤ}
  {x y : Site} {p : ℕ → Site} (a : f.Panel N)

def clock (x : Site) : ℤ :=
  2 * dot (x-a.origin) a.normal - if x ∈ f.black then 0 else 3

theorem clock_base (m : Small N z) (k : Small N j) :
    a.clock (a.base z j) = 2*(2*a.height z+z) := by
  rw [clock,ite_eq_left (a.colors m k).1,sub_zero,base,(a.frame.grid_proj _ _ _ _).1]

theorem clock_outer (m : Small N z) (k : Small N j) :
    a.clock (a.outer z j) = 2*(2*a.height z+z)+1 := by
  rw [clock,ite_eq_right (a.colors m k).2,outer_grid,(a.frame.grid_proj _ _ _ _).1]
  omega

theorem clock_step (sz : Small N z) (sj : -(N : ℤ) < j ∧ j < N)
    (pair : a.Pair z j x) (o : y ∈ f.opps x) :
    a.clock y = a.clock x+1 ∨ a.clock y = a.clock x-1 := by
  have mj : Small N j := by unfold Small; omega
  have col := a.colors sz mj
  have g := (f.mem_opps.mp o).2
  have ne := Adj.ne (f.mem_opps.mp o).1
  rcases (a.sealed sz mj sj).neighbor pair o with h|h|h
  · obtain rfl := pair.resolve_left (fun e => ne (e.trans h.symm))
    rw [h,a.clock_base sz mj,a.clock_outer sz mj]
    omega
  · obtain rfl := pair.resolve_right (fun e => ne (e.trans h.symm))
    change y = a.outer z j at h
    rw [h,a.clock_base sz mj,a.clock_outer sz mj]
    omega
  have adj : Adj a.normal (y-a.base z j) := by
    unfold Adj
    rw [show y-a.base z j-a.normal = y-(a.base z j+a.normal) by abel]
    exact (mem_common.mp h).2
  have t := dot_adj a.frame.normal (mem_common.mp h).1 adj
  rw [dot_comm,dot_sub] at t
  rcases pair with rfl|rfl
  · have white : y ∉ f.black := fun u => g (iff_of_true col.1 u)
    rw [clock,clock,ite_eq_right white,ite_eq_left col.1,dot_sub,dot_sub]
    omega
  · have black : y ∈ f.black := by
      by_contra v
      exact g (iff_of_false col.2 v)
    rw [clock,clock,ite_eq_left black,ite_eq_right col.2,outer,dot_sub,dot_sub,
      dot_add,dot_self a.frame.normal]
    omega

theorem clock_mono (sz : Margin N n z) (sj : Margin N n j)
    (b : a.Pair z j (p 0)) (walk : f.Alternating n p) {r : ℕ} (l : r ≤ i) (h : i < n) :
    a.clock (p r)+r ≤ a.clock (p i)+i := by
  induction i, l using Nat.le_induction with
  | base => exact le_rfl
  | succ i le ih =>
    have bound := ih (by omega)
    obtain ⟨t,k,d,e⟩ := a.travel sz sj b walk (show i < n by omega)
    unfold Margin at sz sj
    unfold Within at d
    have := a.clock_step (by unfold Small; omega) (by omega) e (walk i h)
    omega

/-- The comparison counts sites, including both ends. In the equality
case every step decreases the clock, including at both tips. -/
theorem clock_bound (sz : Margin N n z) (sj : Margin N n j)
    (b : a.Pair z j (p 0)) (walk : f.Alternating n p) (hn : 0 < n)
    {width : ℤ} (gap : a.clock (p 0) - a.clock (p (n-1)) = 2*width-1) :
    2*width ≤ n ∧ ((n : ℤ) = 2*width → ∀ r < n, a.clock (p r) = a.clock (p 0)-r) := by
  have last : n-1 < n := by omega
  have := a.clock_mono sz sj b walk (Nat.zero_le _) last
  refine ⟨by omega,?_⟩
  intro eq r hr
  have left := a.clock_mono sz sj b walk (Nat.zero_le _) hr
  have right := a.clock_mono sz sj b walk (show r ≤ n-1 by omega) last
  omega

end FccHP.Fold.Panel
