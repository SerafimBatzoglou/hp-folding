module

public import FccHP.Markers

/-! A simple path of marked edges cannot pass through a bend. At an
internal visit, one of the two immediately adjacent visits must be an
endpoint at the very same normal pair. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {N n k i : ℕ} {p : ℕ → Site} {x y : Site}

structure MarkedPath (f : Fold w) (n : ℕ) (p : ℕ → Site) : Prop where
  edge : ∀ t, t+1 < n → p (t+1) ∈ f.marks (p t)
  simple : ∀ r < n, ∀ s < n, p r = p s → r = s

theorem arm_path (f : Fold w) {t : Idx w} (a : LongTip k t) :
    f.MarkedPath (2*k) (f.prefixPath t) := by
  refine ⟨fun j l => ?_,fun _ r _ s h => a.distinct r s (f.unique h)⟩
  exact f.mem_marks.mpr ⟨_,rfl,_,a.chain j l,rfl⟩

namespace MarkedPath

theorem alternating (a : f.MarkedPath n p) : f.Alternating n p :=
  fun t l => f.marks_subset _ (a.edge t l)

theorem inside (a : f.MarkedPath n p) (l : 0 < i) (r : i+1 < n) :
    f.marks (p i) = {p (i-1),p (i+1)} := by
  have b := f.marks_symm (a.edge (i-1) (by omega))
  rw [show i-1+1 = i by omega] at b
  have e : p (i-1) ≠ p (i+1) := fun h => by
    have := a.simple (i-1) (by omega) _ r h
    omega
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro z h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact b
    · exact a.edge _ r
  · simpa [e] using f.marks_le (p i)

theorem terminal (a : f.MarkedPath n p) (h : i < n) (m : f.marks (p i) = {x}) :
    i = 0 ∨ i+1 = n := by
  by_contra! bad
  have l := a.inside (i := i) (by omega) (by omega)
  have ne : p (i-1) ≠ p (i+1) := fun e => by
    have := a.simple (i-1) (by omega) (i+1) (by omega) e
    omega
  have eq := congrArg Finset.card (l.symm.trans m)
  simp [ne] at eq

theorem next_to_tip (a : f.MarkedPath n p) (l : 0 < i) (r : i+1 < n)
    (m : f.marks x = {p i}) :
    (i = 1 ∧ p 0 = x) ∨ (i+2 = n ∧ p (n-1) = x) := by
  have hit := f.marks_symm (show p i ∈ f.marks x by rw [m]; exact Finset.mem_singleton_self _)
  rw [a.inside l r,Finset.mem_insert,Finset.mem_singleton] at hit
  rcases hit with e|e
  · have k := a.terminal (i := i-1) (by omega) (x := p i) (by rw [← e,m])
    have j : i-1 = 0 := by omega
    exact .inl ⟨by omega,by rw [← j,← e]⟩
  · have k := a.terminal r (x := p i) (by rw [← e,m])
    exact .inr ⟨by omega,by rw [show n-1 = i+1 by omega,← e]⟩

end MarkedPath

namespace Panel
variable (a : f.Panel N) {z j : ℤ}

def BendRow (z : ℤ) := a.Peak z ∨ a.Valley z

theorem barrier (sz : -(N : ℤ) < z ∧ z < N) (sj : -(N : ℤ) < j ∧ j < N)
    (bend : a.BendRow z) (walk : f.MarkedPath n p)
    (l : 0 < i) (r : i+1 < n) (atRow : a.Pair z j (p i)) :
    (i = 1 ∧ a.Pair z j (p 0)) ∨ (i+2 = n ∧ a.Pair z j (p (n-1))) := by
  obtain ⟨s,t,e,m,h⟩ : ∃ s t, a.Pair z j s ∧ f.marks s = {t} ∧ (p i = s ∨ p i = t) := by
    rcases bend with pk|vl
    · exact ⟨_,_,.inr rfl,a.peak_mark sz sj pk,atRow.symm⟩
    · exact ⟨_,_,.inl rfl,a.valley_mark sz sj vl,atRow⟩
  rcases h with eq|eq
  · rw [← eq] at m
    have k := walk.terminal (by omega) m
    omega
  · rw [← eq] at m
    rcases walk.next_to_tip l r m with ⟨u,v⟩|⟨u,v⟩
    · exact .inl ⟨u,v.symm ▸ e⟩
    · exact .inr ⟨u,v.symm ▸ e⟩

theorem no_internal_bend (sz : -(N : ℤ) < z ∧ z < N) (sj : -(N : ℤ) < j ∧ j < N)
    (walk : f.MarkedPath n p) (l : 2 ≤ i) (r : i+2 < n)
    (atRow : a.Pair z j (p i)) : ¬ a.BendRow z := by
  intro b
  have := a.barrier sz sj b walk (by omega) (by omega) atRow
  omega

end Panel
end FccHP.Fold
