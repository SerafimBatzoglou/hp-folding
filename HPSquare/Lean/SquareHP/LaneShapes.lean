module

public import SquareHP.Banks

/-! Local five-row templates for activations, numbered marks and
    ordinary intervals. The wall uses just the lower three rows. -/
@[expose] public section
namespace SquareHP.Draw

def activeShape (h z : ℕ) (l : ℤ) :=
  bank (roof 118 h z l) (inner 118 (h+1) (l+1) z z) 118

def markShape (V : ℕ) := bank (rim V) (inner V 0 1 (V-2) V) V
def wallShape (S : ℕ) := bank (rim S) (inner S 0 1 (S-1) S) S

theorem active_pair {h z : ℕ} {l : ℤ} (t : 0 < h) (r : 118 < z)
    (even : z%2 = 0) (a : l ≤ 0) (b : 118 ≤ l+z+1) :
    Pair (roof 118 h z l) (inner 118 (h+1) (l+1) z z) 118
      (4*(z+1)+2*h-118) (z^2+118+2*h+2) := by
  refine ⟨Run.active_outer t r a b,Run.active_inner r even ⟨a,by omega⟩,
    active_separate a b,?_,?_⟩
  · unfold roof leg rect; intros; omega
  unfold inner chamber stem rect
  intros; omega

theorem box_pair {d w n : ℕ} (hd : 3 ≤ d) (a : w < d)
    (p : Run (0,-1) (d,-1) (n+1) (inner d 0 1 w d)) :
    Pair (rim d) (inner d 0 1 w d) d (3*d) n := by
  refine ⟨Run.box_outer (by omega),p,rim_separate hd a,?_,?_⟩
  · unfold rim rect; intros; omega
  unfold inner chamber stem rect
  intros; omega

theorem mark_pair {V : ℕ} (h : Rails.Legal V) :
    Pair (rim V) (inner V 0 1 (V-2) V) V (3*V) (V^2-V) := by
  have := h.1
  exact box_pair (by omega) (by omega) (Run.mark_inner h)

theorem wall_pair {S : ℕ} (h : Rails.Legal S) :
    Pair (rim S) (inner S 0 1 (S-1) S) S (3*S) (S^2) := by
  have := h.1
  exact box_pair (by omega) (by omega) (Run.wall_inner h)

theorem straight_parallel (d : ℕ) :
    Parallel d (fun _ => d) (fun i => rect 0 i (d+1) 1) := by
  constructor
  · intro i _
    have r := Run.row 0 i (show 0 < d+1 by omega)
    rw [show 0+↑(d+1:ℕ)-1 = (d:ℤ) by omega] at r
    exact r
  unfold rect
  intros
  omega

end SquareHP.Draw
