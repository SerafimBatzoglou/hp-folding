module

public import CubicHP.Relocate

/-! The first visit to a tile face is uniformly close to the anchor.
The proof applies in either direction along the original backbone. -/
@[expose] public section
namespace CubicHP.Ratio.Grid

structure Original (v : Track) (n : ℕ) : Prop where
  simple : Simple v n
  step : ∀ i < n, Step (v i) (v (i+1))

def volume (m : ℕ) := (cube (radius m)).card

variable {m n : ℕ} {v : Track} {A : Finset ℕ} {c : Cell}

theorem first_edge (a : Original v (volume m)) (h : Inside (radius m - 1) (v 0 - c)) :
    ∃ i, 0 < i ∧ i ≤ volume m ∧ ¬Inside (radius m - 1) (v i - c) ∧
      ∀ j ≤ i, Inside (radius m) (v j - c) := by
  classical
  have e : ∃ i, i ≤ volume m ∧ ¬Inside (radius m-1) (v i - c) := by
    by_contra! all
    have q : Simple (fun j => v j - c) (volume m) :=
      fun i hi j hj eq => a.simple i hi j hj (sub_left_inj.mp eq)
    have b := q.card (cube (radius m)) (fun i hi => mem_cube.mpr ((all i hi).mono (by omega)))
    change volume m + 1 ≤ volume m at b
    omega
  let i := Nat.find e
  have p : i ≤ volume m ∧ ¬Inside (radius m-1) (v i - c) := Nat.find_spec e
  have early (j : ℕ) (hj : j < i) : Inside (radius m-1) (v j - c) := by
    by_contra bad
    exact Nat.find_min e hj ⟨by omega,bad⟩
  have pos : 0 < i := by
    by_contra! d
    have eq : i = 0 := by omega
    exact p.2 (eq.symm ▸ h)
  refine ⟨i,pos,p.1,p.2,fun j hj => ?_⟩
  rcases hj.lt_or_eq with lt|rfl
  · exact (early j lt).mono (by omega)
  intro d
  have u := early (i-1) (by omega) d
  have t := (a.step (i-1) (by omega)).bound d
  rw [Nat.sub_add_cancel pos] at t
  simp only [Pi.sub_apply] at u ⊢
  omega

namespace Layout

variable (L : Layout m v A)

def Local (a b : ℕ) := ∀ i, a ≤ i → i ≤ b → L.Active i ∧ L.home i = L.home a

theorem loc_of_same {a b j : ℕ} (hj : j ∈ A) (le : a ≤ b)
    (h : ∀ i, a ≤ i → i ≤ b → L.home i = L.home j) : L.Local a b := by
  intro i p q
  have eq := h i p q
  exact ⟨by unfold Active; rw [eq]; exact L.active hj, eq.trans (h a le_rfl le).symm⟩

theorem exit_gate {a i : ℕ} (ha : a ∈ A) (same : L.home i = L.home a)
    (e : ¬Inside (radius m - 1) (v i - L.home a)) : L.place i ∈ L.bank.border := by
  have h : L.Active i := by unfold Active; rw [same]; exact L.active ha
  exact ⟨_,L.landed h,by rw [L.relative h,same]; exact e⟩

theorem left {i : ℕ} (w : Original v n) (a : i ∈ A) (h : i + volume m ≤ n) :
    ∃ j, i < j ∧ j ≤ i + volume m ∧ L.Local i j ∧ L.place j ∈ L.bank.border := by
  have u : Original (fun k => v (i+k)) (volume m) :=
    ⟨fun _ _ _ _ eq => Nat.add_left_cancel (w.simple _ (by omega) _ (by omega) eq),
     fun k hk => w.step _ (by omega)⟩
  obtain ⟨k,hk,le,e,b⟩ := first_edge (c := L.home i) u (L.deep i a)
  refine ⟨i+k,by omega,by omega,L.loc_of_same a (by omega) ?_,
    L.exit_gate a (L.together (b k le_rfl)) e⟩
  intro j p q
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le p
  exact L.together (b t (by omega))

theorem right {i : ℕ} (w : Original v n) (a : i ∈ A) (h : volume m ≤ i) (hi : i ≤ n) :
    ∃ j, j < i ∧ i ≤ j + volume m ∧ L.Local j i ∧ L.place j ∈ L.bank.border := by
  have u : Original (fun k => v (i-k)) (volume m) := by
    constructor
    · intro j p k q e
      have := w.simple (i-j) (by omega) (i-k) (by omega) e
      omega
    intro k hk
    have t := (w.step (i-(k+1)) (by omega)).symm
    rw [show i-(k+1)+1 = i-k by omega] at t
    exact t
  obtain ⟨k,hk,le,e,b⟩ := first_edge (c := L.home i) u (L.deep i a)
  refine ⟨i-k,by omega,by omega,L.loc_of_same a (by omega) ?_,
    L.exit_gate a (L.together (b k le_rfl)) e⟩
  intro j p q
  have t := b (i-j) (by omega)
  rw [Nat.sub_sub_self q] at t
  exact L.together t

end Layout
end CubicHP.Ratio.Grid
