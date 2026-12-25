module

public import FccHP.Exact

/-! A maximal alternating interval of the actual binary word. Index it
from its P end, independently of the direction along the word. All
membership and length conditions are independent of the fold. -/
@[expose] public section
namespace FccHP
variable {w : Word} {k M : ℕ} {i j : Idx w}

structure Piece (w : Word) (k M : ℕ) where
  start : Idx w
  half : ℕ
  pos : 0 < half
  long : k ≤ half
  bound : 2*half ≤ M
  run : LongTip half start
  white : start ∉ hs w
  black : arm start (2*half-1) ∈ hs w
  stop : Tip (arm start (2*half-1))

namespace Piece
variable (a : Piece w k M) {r s : ℕ}

abbrev len := 2*a.half
abbrev atIdx (r : ℕ) := arm a.start r
abbrev finish := a.atIdx (a.len-1)
def letters := (Finset.range a.len).image a.atIdx

theorem two : 2 ≤ a.len := by unfold len; have := a.pos; omega

theorem mem : i ∈ a.letters ↔ ∃ r < a.len, a.atIdx r = i := by
  simp only [letters,Finset.mem_image,Finset.mem_range]

theorem start_mem : a.start ∈ a.letters :=
  a.mem.mpr ⟨0,by have := a.two; omega,arm_zero _⟩

theorem finish_mem : a.finish ∈ a.letters :=
  a.mem.mpr ⟨a.len-1,by have := a.two; omega,rfl⟩

theorem size : a.letters.card = a.len := by
  have inj : Set.InjOn a.atIdx (Finset.range a.len) :=
    fun _ r' _ s' e => a.run.distinct (Finset.mem_range.mp r') (Finset.mem_range.mp s') e
  rw [letters,Finset.card_image_of_injOn inj,Finset.card_range]

theorem walk (f : Fold w) : f.MarkedPath a.len (f.prefixPath a.start) := f.arm_path a.run

theorem tips (r' : r < a.len) (h : Tip (a.atIdx r)) : r = 0 ∨ r+1 = a.len := by
  by_cases e : r+1 < a.len
  · exact .inl (a.run.tip_at e h)
  · omega

theorem white_tip (r' : i ∈ a.letters) (g : Tip i) (h : i ∉ hs w) : i = a.start := by
  obtain ⟨r,m,rfl⟩ := a.mem.mp r'
  rcases a.tips m g with e|e
  · subst r; exact arm_zero _
  · rw [show r = a.len-1 by omega] at h
    exact (h a.black).elim

theorem black_tip (r' : i ∈ a.letters) (g : Tip i) (h : i ∈ hs w) : i = a.finish := by
  obtain ⟨r,m,rfl⟩ := a.mem.mp r'
  rcases a.tips m g with e|e
  · subst r
    have eq : a.atIdx 0 = a.start := arm_zero _
    exact (a.white (eq ▸ h)).elim
  · rw [show r = a.len-1 by omega]

theorem closed (e : i ∈ a.letters) (h : j ∈ alt i) : j ∈ a.letters := by
  obtain ⟨r,m,rfl⟩ := a.mem.mp e
  have len := a.two
  have next (l : r+1 < a.len) : a.atIdx (r+1) ∈ alt (a.atIdx r) := a.run.chain r l
  have prev (l : 0 < r) : a.atIdx (r-1) ∈ alt (a.atIdx r) := by
    have t := alt_symm (a.run.chain (r-1) (show r-1+1 < a.len by omega))
    rwa [show r-1+1 = r by omega] at t
  by_cases zero : r = 0
  · have t : Tip (a.atIdx r) := by rw [zero,atIdx,arm_zero]; exact a.run.one
    exact a.mem.mpr ⟨r+1,by omega,Finset.card_le_one.mp t.le _ (next (by omega)) _ h⟩
  by_cases last : r+1 = a.len
  · have t : Tip (a.atIdx r) := by rw [show r = a.len-1 by omega]; exact a.stop
    exact a.mem.mpr ⟨r-1,by omega,Finset.card_le_one.mp t.le _ (prev (by omega)) _ h⟩
  have ne : a.atIdx (r-1) ≠ a.atIdx (r+1) := fun g => by
    have := a.run.distinct (show r-1 < a.len by omega) (show r+1 < a.len by omega) g
    omega
  have eq : ({a.atIdx (r-1),a.atIdx (r+1)} : Finset (Idx w)) = alt (a.atIdx r) := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset (prev (by omega)) (Finset.singleton_subset_iff.mpr (next (by omega)))
    · rw [Finset.card_pair ne]
      exact alt_le _
  rw [← eq,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with e'|e'
  · exact a.mem.mpr ⟨r-1,by omega,e'.symm⟩
  · exact a.mem.mpr ⟨r+1,by omega,e'.symm⟩

theorem shared {b : Piece w k M} (m : i ∈ a.letters) (g : i ∈ b.letters) :
    b.letters ⊆ a.letters := by
  have all (r : ℕ) (h : r < b.len) : b.atIdx r ∈ a.letters ↔ b.start ∈ a.letters := by
    induction r with
    | zero => rw [atIdx,arm_zero]
    | succ r ih =>
      have l := b.run.chain r h
      exact Iff.trans ⟨fun z => a.closed z (alt_symm l),fun z => a.closed z l⟩ (ih (by omega))
  obtain ⟨r,hr,rfl⟩ := b.mem.mp g
  intro t ht
  obtain ⟨s,hs,rfl⟩ := b.mem.mp ht
  exact (all s hs).mpr ((all r hr).mp m)

theorem unique {b : Piece w k M} (m : i ∈ a.letters) (g : i ∈ b.letters) : a = b := by
  have e := Finset.Subset.antisymm (b.shared g m) (a.shared m g)
  have eq := b.white_tip (by rw [← e]; exact a.start_mem) a.run.one a.white
  have sizes := congrArg Finset.card e
  rw [a.size,b.size] at sizes
  have same : a.half = b.half := by unfold len at sizes; omega
  cases a
  cases b
  cases eq
  cases same
  rfl

end Piece
end FccHP
