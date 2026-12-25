module

public import FccHP.Column

/-! Affine coordinates for an arbitrary FCC frame. The three scalar
coordinates s, t, z in the manuscript are 2i+z, 2j+z, z. -/
@[expose] public section
namespace FccHP

def grid (x d v p : Site) (z j i : ℤ) := x + z • p + j • v + i • d

variable {x d v p q : Site} {z j i z' j' i' : ℤ} {N : ℕ}

theorem grid_normal (x d v p : Site) (z j i : ℤ) :
    grid x d v p z j (i+1) = grid x d v p z j i + d := by
  rw [grid,grid,add_zsmul,one_zsmul]; abel

theorem grid_back (x d v p : Site) (z j i : ℤ) :
    grid x d v p z j (i-1) = grid x d v p z j i - d := by
  rw [grid,grid,sub_zsmul,one_zsmul,sub_eq_add_neg]; abel

theorem grid_axial (x d v p : Site) (z j i : ℤ) :
    grid x d v p z (j+1) i = grid x d v p z j i + v := by
  rw [grid,grid,add_zsmul,one_zsmul]; abel

theorem grid_up (x d v p : Site) (z j i : ℤ) :
    grid x d v p (z+1) j i = grid x d v p z j i + p := by
  rw [grid,grid,add_zsmul,one_zsmul]; abel

theorem grid_shift (x d v p : Site) (z j i : ℤ) :
    grid x d v p z j i = grid x d v p z 0 i + j • v := by
  rw [grid,grid,zero_zsmul]; abel

theorem Frame.grid_proj (b : Frame d v p q) (x : Site) (z j i : ℤ) :
    dot (grid x d v p z j i - x) d = 2*i+z ∧
    dot (grid x d v p z j i - x) v = 2*j+z ∧
    dot (grid x d v p z j i - x) p - dot (grid x d v p z j i - x) q = 2*z := by
  have dp := dot_adj b.normal b.up b.shifted
  have dq := dot_adj b.normal b.down b.exchange.shifted
  have vp := dot_adj b.axis b.up b.up'
  have vq := dot_adj b.axis b.down b.down'
  simp only [grid,dot_sub,dot_add,dot_zscale,dot_self b.normal,dot_self b.axis,dot_self b.up,
    dp,dq,vp,vq,b.dv,b.pq,dot_comm p d,dot_comm p v,dot_comm v d]
  omega

theorem Frame.grid_eq (b : Frame d v p q)
    (h : grid x d v p z j i = grid x d v p z' j' i') : z = z' ∧ j = j' ∧ i = i' := by
  have l := b.grid_proj x z j i
  have r := b.grid_proj x z' j' i'
  rw [h] at l
  omega

theorem Frame.grid_box (b : Frame d v p q) (x : Site)
    (a : Small N z) (k : Small N j) (l : Small (N+2) i) :
    grid x d v p z j i ∈ box (3*N+2) x :=
  box_mono (box_add (box_add (zalong b.up x a) (zalong b.axis _ k))
    (zalong b.normal _ l)) (by omega)

def Slope (u : ℤ → ℤ) := ∀ z, u (z+1) = u z ∨ u (z+1) = u z-1

theorem Slope.control {u : ℤ → ℤ} (s : Slope u) (a : Small 2 (u 0)) (b : Small N z) :
    Small (N+2) (u z) := by
  have bound (n : ℕ) :
      Small (n+2) (u n) ∧ Small (n+2) (u (-(n : ℤ))) := by
    induction n with
    | zero => simpa using And.intro a a
    | succ n ih =>
      have pos := s n
      have neg := s (-((n+1 : ℕ) : ℤ))
      rw [show -((n+1 : ℕ) : ℤ)+1 = -(n : ℤ) by omega] at neg
      unfold Small at *
      simp only [Nat.cast_succ] at neg ⊢
      omega
  by_cases m : 0 ≤ z
  · have k := (bound z.toNat).1
    rw [Int.toNat_of_nonneg m] at k
    unfold Small at *
    omega
  · have k := (bound (-z).toNat).2
    rw [Int.toNat_of_nonneg (by omega),neg_neg] at k
    unfold Small at *
    omega

theorem Slope.dual {u : ℤ → ℤ} (s : Slope u) (a : ℤ) : Slope (fun z => a-z-u z) := by
  intro z
  have k := s z
  dsimp
  omega

theorem Slope.add_const {u : ℤ → ℤ} (s : Slope u) (a : ℤ) : Slope (fun z => a+u z) := by
  intro z
  have k := s z
  dsimp
  omega

end FccHP
