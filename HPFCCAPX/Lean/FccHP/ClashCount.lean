module

public import FccHP.WindowLoss

/-! Bound all child collisions whose parent references are close.
The executable predicate examines pairs directly, never windows. -/
@[expose] public section
namespace FccHP.Coding
variable {α β γ δ : Type} {X : Finset α} {Z : Finset Site} {S R n m K : ℕ}
  {loc : α → Site} {c : Site}
variable [DecidableEq β] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
  {D : ℕ} {sym : α → β} {gen : β × δ → γ} {Y : Finset (α × δ)}

theorem clash_count (expands : Expands gen K n)
    (size : ∀ c, (window X loc (2*S) c).card ≤ K)
    (mult : ∀ c b, ((window X loc (2*S) c).filter (fun i => sym i = b)).card ≤ D) :
    (clashes X loc sym gen S).card*n ≤ X.card*Fintype.card δ*(16*D) := by
  rw [show X.card*Fintype.card δ*(16*D) = X.card*(Fintype.card δ*2*D)*8 by
    rw [show 16 = 2*8 by decide]; ac_rfl]
  apply charge_windows _ (fun i => loc i.1) _ loc S
  intro c
  refine local_loss expands (size c) (mult c) ?_ ?_
  · intro i m
    obtain ⟨a,l⟩ := mem_window.mp m
    have p := Finset.mem_product.mp (mem_clashes.mp a).1
    exact Finset.mem_product.mpr ⟨mem_window.mpr ⟨p.1,box_mono l (by omega)⟩,p.2⟩
  · intro i m
    obtain ⟨a,l⟩ := mem_window.mp m
    obtain ⟨j,h,near,other⟩ := (mem_clashes.mp a).2
    have p := Finset.mem_product.mp h
    exact ⟨j,Finset.mem_product.mpr
      ⟨mem_window.mpr ⟨p.1,box_mono (box_add l near) (by omega)⟩,p.2⟩,other⟩

def DistinctNearby (X : Finset α) (loc : α → Site) (sym : α → β) (label : α → γ) (S : ℕ) :=
  ∀ i ∈ X, ∀ j ∈ X, loc j ∈ box (4*S) (loc i) → sym i = sym j → label i = label j

theorem DistinctNearby.multiplicity {label : α → γ}
    (ok : DistinctNearby X loc sym label S)
    (copies : ∀ a, (X.filter (fun i => label i = a)).card ≤ D) (c : Site) (b : β) :
    ((window X loc (2*S) c).filter (fun i => sym i = b)).card ≤ D := by
  let A := (window X loc (2*S) c).filter (fun i => sym i = b)
  by_cases e : A.Nonempty
  · obtain ⟨i,mi⟩ := e
    obtain ⟨wi,si⟩ := Finset.mem_filter.mp mi
    apply le_trans _ (copies (label i))
    apply Finset.card_le_card
    intro j mj
    obtain ⟨wj,sj⟩ := Finset.mem_filter.mp mj
    have x := (mem_window.mp wi).1
    have y := (mem_window.mp wj).1
    exact Finset.mem_filter.mpr ⟨y,ok j y i x (diameter wj wi) (sj.trans si.symm)⟩
  · change A.card ≤ D
    rw [Finset.not_nonempty_iff_eq_empty.mp e,Finset.card_empty]
    exact Nat.zero_le _

end FccHP.Coding
