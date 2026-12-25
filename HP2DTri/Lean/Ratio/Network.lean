module
public import Ratio.Switch

/-! Right-to-left data dependencies of a finite switch network.
Each layer may copy a slot. Invertibility is unnecessary. -/
@[expose] public section
namespace Ratio.Lanes

abbrev Net := List Switch
def route (net : Net) (x : ℕ) := net.foldl (fun y s => s.apply y) x
def source (net : Net) (i : ℕ) := net.foldr (fun s j => s.source j) i
def network (n : ℕ) (net : Net) := net.all (fun s => s.test n)

theorem network_ok {n : ℕ} {net : Net} (ok : network n net) (x i : ℕ) (hi : i < n) :
    source net i < n ∧ get (route net x) i = get x (source net i) := by
  induction net generalizing x with
  | nil => exact ⟨hi,rfl⟩
  | cons s t ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨j,eq⟩ := ih b (s.apply x)
    obtain ⟨e,u⟩ := s.valid a x _ j
    exact ⟨e,eq.trans u⟩

def index {n : ℕ} {net : Net} (ok : network n net) (i : Fin n) : Fin n :=
  ⟨source net i.val,(network_ok ok 0 _ i.isLt).1⟩

theorem lookup {n : ℕ} {net : Net} (ok : network n net) (x : ℕ) (i : Fin n) :
    get (route net x) i.val = get x (index ok i).val := (network_ok ok x _ i.isLt).2

theorem routed_bound {n x c : ℕ} {net : Net} (ok : network n net) (b : Bounded n x c) :
    Bounded n (route net x) c := by
  intro i hi
  obtain ⟨range,eq⟩ := network_ok ok x _ hi
  rw [eq]
  exact b _ range

theorem plus_const {n x c k : ℕ} (b : Bounded n x c) (h : c+k < 1024)
    {i : ℕ} (hi : i < n) : get (x + fill n k) i = get x i + k := by
  rw [get_add (n := n) _ i hi,get_fill (by omega) _ _ hi]
  intro j hj
  rw [get_fill (by omega) _ _ hj]
  have := b _ hj
  omega

theorem plus_bound {n x c k : ℕ} (b : Bounded n x c) (h : c+k ≤ 511) :
    Bounded n (x + fill n k) 511 := by
  intro i hi
  rw [plus_const b (by omega) hi]
  have := b _ hi
  omega

end Ratio.Lanes
