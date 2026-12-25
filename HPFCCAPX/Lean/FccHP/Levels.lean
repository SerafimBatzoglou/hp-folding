module

public import FccHP.Prefixes

/-! Capacity of a stack of flat lattice levels. -/
@[expose] public section
namespace FccHP

variable {x y z n m : Site} {R L : ℕ}

theorem dot_right_neg (x n : Site) : dot x (-n) = -dot x n := by
  rw [dot_comm,dot_neg,dot_comm]

theorem band_card (R : ℕ) (x : ℤ) : (band R x).card = 2*R+1 := by
  rw [band,Int.card_Icc]
  omega

theorem levels_bound (a : n ∈ tilts) {S : Finset Site}
    (h : ∀ y ∈ S, y ∈ box R x ∧ Small L (dot y n - dot x n)) :
    S.card ≤ (2*R+1)*((2*R+1)*(2*L+1)) := by
  let T := band R x.1 ×ˢ (band R x.2.1 ×ˢ band L (dot x n))
  have bd : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun y => (y.1,y.2.1,dot y n))
    · intro y i
      obtain ⟨j,k⟩ := h y i
      simp only [T,box,band,Finset.mem_coe,Finset.mem_product,Finset.mem_Icc,Small] at j k ⊢
      omega
    · intro y _ z _ eq
      simp only [Prod.mk.injEq] at eq
      exact tilt_eq a eq.1 eq.2.1 eq.2.2
  simpa only [T,Finset.card_product,band_card] using bd

namespace Fold
variable {w : Word} {f : Fold w} {B : Finset Site} {i k : Idx w}

theorem Flat.levels (a : f.Flat n x) (r : f.Reach B x y)
    (g : ∀ t ∈ B, (f.opps t).card ≤ 3) :
    (f.Flat n y ∧ dot y n = dot x n) ∨ (f.Flat (-n) y ∧ dot y n = dot x n + 2) := by
  induction r with
  | start => exact .inl ⟨a,rfl⟩
  | step _ l o ih =>
    rcases ih with ⟨b,k⟩|⟨b,k⟩
    · have c := b.reflect o (g _ l)
      rw [b.2,face_mem,dot_sub] at o
      exact .inr ⟨c,by omega⟩
    · have c := b.reflect o (g _ l)
      rw [neg_neg] at c
      rw [b.2,face_mem,dot_right_neg,dot_sub] at o
      exact .inl ⟨c,by omega⟩

theorem prefix_levels (c : f.Clean (30*L+30) x) (h : f.NoBend (30*L+30) x)
    (a : f.Flat n y) (by' : y ∈ f.black) (e : Adj x y) (l : 2 ≤ L)
    (u : Prefix L i) (near : f.pos i ∈ box (2*L) x) (eq : dot (f.pos i) n = dot x n)
    (j : k ∈ segment L i) :
    f.pos k ∈ box (3*L) x ∧ Small 4 (dot (f.pos k) n - dot x n) := by
  obtain ⟨t,m,b,o⟩ := f.prefix_head u l
  have edge := f.step _ _ m
  have nt := box_add near (adj_box edge)
  have nt' : f.pos t ∈ box (2*L+2) y :=
    box_mono (box_add (box_symm (adj_box e)) nt) (by omega)
  obtain ⟨p,q⟩ := (c.shift (s := 2) nt).clear.flat o b (h _ (box_mono nt (by omega)))
  have axis := a.parallel q (lattice_black by') (lattice_black b)
    (c.shift (adj_box e)) (h.shift (adj_box e)) nt'
  have r := f.prefix_path u m j
  have cap (z : Site) (z' : z ∈ box L (f.pos i)) : (f.opps z).card ≤ 3 := by
    have f' := box_add near z'
    exact (c.shift (s := 3) f').degree_le_three (h.shift (s := 1) f')
  have levels := q.levels r cap
  have step := tilt_levels a.1 edge
  rw [dot_sub] at step
  refine ⟨box_mono (box_add near r.mem) (by omega),?_⟩
  unfold Small
  rcases axis with rfl|rfl
  · omega
  · rw [dot_right_neg,dot_right_neg] at levels
    omega

end Fold
end FccHP
