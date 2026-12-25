module

public import HP3D.LongPicks

/-! Trim both ends by at most three steps. Any removed representative is identified by its index from that end. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Long
open Grid Lower FccHP Tube

structure Roster (τ : ℕ → Prop) (n k : ℕ) (r : ℕ → ℕ) : Prop where
  picks : Picks τ n k r
  margins : ∀ i < k, 1 ≤ r i ∧ r i < n

variable {τ : ℕ → Prop} {w : Gaps} {n k a b : ℕ} {r : ℕ → ℕ}

def Loss (τ : ℕ → Prop) (a l : ℕ) : Prop :=
  l = 0 ∨ (l = 1 ∧ ∃ i, 2 ≤ i ∧ i ≤ a ∧ τ i)

theorem crop (h : Reps w k r) (d : 7 ≤ k) (left : a ≤ 3) (right : b ≤ 3) :
    ∃ l t u, Loss (Mark r k) a l ∧ Loss (fun i => Mark r k (Lower.span w-i)) b t ∧
      l ≤ 1 ∧ t ≤ 1 ∧ Roster (fun i => Mark r k (a+i)) (Lower.span w-a-b) (k-l-t) u := by
  let l := if a < r 0 then 0 else 1
  let t := if r (k-1)+b < Lower.span w then 0 else 1
  have L : l ≤ 1 := by unfold l; split <;> decide
  have R : t ≤ 1 := by unfold t; split <;> decide
  have first := (h.1 0 (by omega)).2
  have last := (h.1 (k-1) (by omega)).2
  unfold Face.Inside at first last
  have bounds (i : ℕ) (e : i < k-l-t) : a < r (l+i) ∧ r (l+i)+b < Lower.span w := by
    have z := spaced h (i:=0) (j:=l+i) (by omega) (by omega)
    have y := spaced h (i:=l+i) (j:=k-1) (by omega) (by omega)
    constructor
    · by_cases f : a < r 0
      · omega
      have : l = 1 := ite_eq_right f
      omega
    by_cases f : r (k-1)+b < Lower.span w
    · omega
    have : t = 1 := ite_eq_right f
    omega
  refine ⟨l,t,fun i => r (l+i)-a,?_,?_,L,R,⟨?_,?_⟩,?_⟩
  · unfold l
    split
    · exact .inl rfl
    exact .inr ⟨rfl,r 0,first.1,by omega,0,by omega,rfl⟩
  · unfold t
    split
    · exact .inl rfl
    exact .inr ⟨rfl,Lower.span w-r (k-1),by omega,by omega,k-1,by omega,by omega⟩
  · intro i e
    have := bounds i e
    dsimp only
    exact ⟨by omega,l+i,by omega,by omega⟩
  · intro i e
    have := bounds i (by omega)
    have z := h.2 (l+i) (by omega)
    rw [Nat.add_assoc] at z
    dsimp only
    omega
  intro i e
  have := bounds i e
  omega

theorem Roster.inner (h : Roster τ n k r) :
    Picks (fun i => τ (1+i)) (n-2) k (fun i => r i-1) := by
  constructor
  · intro i e
    have := h.margins i e
    dsimp
    rw [show 1+(r i-1)=r i by omega]
    exact ⟨by omega,(h.picks.1 _ e).2⟩
  intro i e
  have := h.picks.2 i e
  have := h.margins i (by omega)
  dsimp only
  omega

theorem Roster.space (h : Roster τ n k r) (d : 2 ≤ k) : 4 ≤ n := by
  have := h.margins 0 (by omega)
  have := h.margins 1 (by omega)
  have e : r 0 + 2 ≤ r 1 := h.picks.2 0 (by omega)
  omega

theorem Roster.spacing (h : Roster τ n k r) {i j : ℕ} (d : i ≤ j) (e : j < k) :
    r i + 2*(j-i) ≤ r j := by
  induction j, d using Nat.le_induction with
  | base => simp
  | succ j t ih =>
    have := h.picks.2 j e
    specialize ih (by omega)
    omega

theorem Roster.peel (h : Roster τ n k r) (d : 5 ≤ k) :
    ∃ i j u, 0 < i ∧ i+4 ≤ j ∧ j < n ∧ τ i ∧ τ j ∧
      Roster (fun a => τ (i+a)) (j-i) (k-2) u := by
  have a := h.margins 0 (by omega)
  have b := h.margins (k-1) (by omega)
  have c := h.spacing (i:=0) (j:=k-1) (by omega) (by omega)
  have e (i : ℕ) (t : i < k-2) : r 0+2 ≤ r (i+1) ∧ r (i+1)+2 ≤ r (k-1) := by
    have := h.spacing (i:=0) (j:=i+1) (by omega) (by omega)
    have := h.spacing (i:=i+1) (j:=k-1) (by omega) (by omega)
    omega
  refine ⟨r 0,r (k-1),fun i => r (i+1)-r 0,a.1,by omega,b.2,
    (h.picks.1 0 (by omega)).2,(h.picks.1 (k-1) (by omega)).2,⟨?_,?_⟩,?_⟩
  · intro i t
    have := e i t
    dsimp only
    rw [show r 0+(r (i+1)-r 0)=r (i+1) by omega]
    exact ⟨by omega,(h.picks.1 _ (by omega)).2⟩
  · intro i t
    have := e i (by omega)
    have := h.picks.2 (i+1) (by omega)
    dsimp only
    omega
  intro i t
  have := e i t
  omega

end Long

end HP3D.Profile.Runs.Returns
