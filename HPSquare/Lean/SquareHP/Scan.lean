module

public import SquareHP.Contour

/-! A one-dimensional certificate for a filled slice. Give each contour
    crossing weight d and each missing face weight one. -/
@[expose] public section
namespace SquareHP.Scan

theorem propagate {α : Type} (f : ℤ → α) {a b : ℤ} (le : a ≤ b)
    (step : ∀ t, a < t → t ≤ b → f (t-1) = f t) : f a = f b := by
  have move (n : ℕ) (h : a+n ≤ b) : f a = f (a+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have p := step (a+(n.succ : ℤ)) (by omega) h
      rw [show a+(n.succ : ℤ)-1 = a+n by omega] at p
      exact (ih (by omega)).trans p
  have := move (b-a).toNat (by omega)
  rwa [show a+(↑(b-a).toNat : ℤ) = b by omega] at this

def price (d : ℤ) (E M : Finset ℤ) : ℤ := d*E.card + M.card

def Clean (f : ℤ → ℤ) (E : Finset ℤ) (l h d : ℤ) : Prop :=
  ∃ u v, l ≤ u ∧ u < l+d ∧ h-d < v ∧ v ≤ h ∧ u < v ∧
    E = {u,v} ∧ (∀ t, f t ≠ 0 ↔ u ≤ t ∧ t < v) ∧
    f (u-1) ≠ f u ∧ f (v-1) ≠ f v

structure Line (f : ℤ → ℤ) (E M : Finset ℤ) (l h : ℤ) : Prop where
  limited : ∀ t, f t ≠ 0 → l ≤ t ∧ t < h
  missing : ∀ t, l ≤ t → t < h → f t = 0 → t ∈ M
  changes : ∀ t, f (t-1) ≠ f t → t ∈ E

namespace Line
variable {f : ℤ → ℤ} {E M : Finset ℤ} {l h d : ℤ} (A : Line f E M l h)
include A

theorem gap {x y : ℤ} (a : l ≤ x) (b : y ≤ h) (c : x ≤ y)
    (zero : ∀ t, x ≤ t → t < y → f t = 0) : y-x ≤ (M.card : ℤ) := by
  have sub : Finset.Ico x y ⊆ M := by
    intro t ht
    obtain ⟨u,v⟩ := Finset.mem_Ico.mp ht
    exact A.missing t (by omega) (by omega) (zero t u v)
  rw [← Int.card_Ico_of_le x y c]
  exact Int.ofNat_le.mpr (Finset.card_le_card sub)

theorem bound (pos : 0 < d) (wide : 3*d ≤ h-l) :
    2*d ≤ price d E M ∧ (price d E M < 3*d → Clean f E l h d) := by
  by_cases expensive : 3*d ≤ price d E M
  · exact ⟨by omega,by intro; omega⟩
  let I := (Finset.Ico l h).filter (fun t => f t ≠ 0)
  have nz (t) : t ∈ I ↔ f t ≠ 0 :=
    ⟨fun m => (Finset.mem_filter.mp m).2,
     fun p => Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (A.limited t p),p⟩⟩
  unfold price at expensive ⊢
  have nonempty : I.Nonempty := by
    by_contra n
    have := A.gap le_rfl le_rfl (by omega) (fun t _ _ =>
      by_contra fun p => n ⟨t,(nz t).mpr p⟩)
    have := mul_nonneg pos.le (show 0 ≤ (E.card:ℤ) by omega)
    omega
  obtain ⟨u,mu,minimal⟩ := I.exists_min_image id nonempty
  obtain ⟨w,mw,maximal⟩ := I.exists_max_image id nonempty
  have ends (t) (b : f t ≠ 0) : u ≤ t ∧ t ≤ w :=
    ⟨minimal t ((nz t).mpr b),maximal t ((nz t).mpr b)⟩
  have p := (nz u).mp mu
  have q := (nz w).mp mw
  have le := (ends u p).2
  have left := A.limited u p
  have right := A.limited w q
  have before (t) (lt : t < u) : f t = 0 := by_contra fun n => (not_le.mpr lt) (ends t n).1
  have after (t) (lt : w < t) : f t = 0 := by_contra fun n => (not_le.mpr lt) (ends t n).2
  have x : f (u-1) ≠ f u := by rw [before _ (by omega)]; exact Ne.symm p
  have y : f (w+1-1) ≠ f (w+1) := by rw [add_sub_cancel_right,after (w+1) (by omega)]; exact q
  have sub : ({u,w+1} : Finset ℤ) ⊆ E := Finset.insert_subset (A.changes _ x)
    (Finset.singleton_subset_iff.mpr (A.changes _ y))
  have two : ({u,w+1} : Finset ℤ).card = 2 := Finset.card_pair (by omega)
  have lower := Finset.card_le_card sub
  have count : E.card = 2 := by
    by_contra bad
    have := mul_le_mul_of_nonneg_left (show (3:ℤ) ≤ E.card by omega) pos.le
    omega
  have eq := (Finset.eq_of_subset_of_card_le sub (by omega)).symm
  rw [count] at expensive ⊢
  have small := A.gap (x := l) (y := u) le_rfl (by omega) (by omega) (fun t _ => before t)
  have top := A.gap (x := w+1) (y := h) (by omega) le_rfl (by omega)
    (fun t a _ => after t (by omega))
  refine ⟨by omega,fun _ => ⟨u,w+1,by omega,by omega,by omega,by omega,by omega,eq,?_,x,y⟩⟩
  intro t
  constructor
  · intro n
    have := ends t n
    omega
  · rintro ⟨a,b⟩
    have r := propagate f a (fun k lo hi => by
      by_contra ne
      have mem := A.changes k ne
      rw [eq,Finset.mem_insert,Finset.mem_singleton] at mem
      omega)
    exact r ▸ p

end Line
end SquareHP.Scan
