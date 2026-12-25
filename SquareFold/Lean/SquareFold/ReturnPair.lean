module

public import SquareFold.ReturnEnd

/-! In a regular return the replay reserve exceeds the posted
bonus by at least one if the Y unit is unmarked. -/
@[expose] public section
namespace SquareFold.Units.Bonus
variable {s t : Finset ℤ} {x y : ℤ}

theorem unmarked_head_code (hy : y ∈ heads t) (free : y ∉ hits t s) :
    y ∉ marks t s ∧ Tag.code t s y ≤ 2 := by
  have notFirst : y ∉ marks t s :=
    fun h => free (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,(Finset.mem_filter.mp hy).2⟩))
  refine ⟨notFirst,?_⟩
  by_cases pair : y ∈ pairs t
  · have notLast : y+2 ∉ marks t s := by
      intro last
      apply free
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨y+2, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨last,by simpa using pair⟩,by simpa using notFirst⟩,by omega⟩
    simp only [Tag.code,pair,notFirst,notLast,↓reduceIte]
    split <;> decide
  simp only [Tag.code,pair,notFirst,↓reduceIte]
  decide

theorem unmarked_head_bonus : ∀ i j : Tag.T, j ≤ 2 → Tag.bonus i j ≤ 1 := by decide +kernel

theorem unmarked_head_posted (hy : y ∈ heads t) (free : y ∉ hits t s) (no : ¬ overlap s t x y) :
    posted s t x y ≤ 1 := by
  obtain ⟨a,b⟩ := not_or.mp no
  obtain ⟨u,v⟩ := unmarked_head_code hy free
  simp only [posted,a,b,↓reduceIte]
  split
  · simp [outside,u]
  exact unmarked_head_bonus _ _ v

end SquareFold.Units.Bonus

namespace SquareFold.Sites
open SquareHP SquareFold.Units Drawing
open Drawing.Opening (loss)
open Replay (Event translate dues assigned)
variable {w : Word} {b : Board w} {s t X Y : Finset ℤ} {a c x y u v H k : ℤ}
  {p : ℕ} {q : ℤ × ℤ}

theorem Match.nextExtra (h : Match b s t a c x y) (prev : History b true p u v H)
    (pv : p=1 ∨ p=2) (l : b.hit u) (r : b.right v)
    (et : Entry s a x u p) (ft : Entry t c y v p) (no : ¬ overlap s t a c)
    (free : c ∉ Bonus.hits t s) :
    History b true 0 (x+extra s a) (y+extra t c) (H+1+assigned true s t a c) := by
  let i := Tag.code s t a
  let j := Tag.code t s c
  have k := Bonus.unmarked_head_posted h.right.head free no
  have := h.caps
  obtain ⟨m₀,a₀,b₀⟩ := full_rule true (by omega : p ≤ 2) i j
  rw [← m₀]
  apply prev.next (z := .pair i j) (by omega) ⟨by omega,trivial⟩ _ _ (h.clear.mpr no)
  · have cost : dues true p (.pair i j) = Replay.price i j + 2 := by
      rcases pv with rfl|rfl <;> rfl
    have pos : 0 ≤ loss (b.n-gap x y) := by unfold loss; split <;> omega
    simp only [assigned,basic,no,↓reduceIte,cost,i,j,Replay.price_label h.left.head h.right.head]
    omega
  · rw [a₀]
    exact h.left.full_chain l et true j
  rw [b₀]
  exact h.right.full_chain r ft true i

inductive Return {w : Word} (b : Board w) (s t : Finset ℤ) (k : ℤ) (q : ℤ × ℤ) : ℤ → Prop
  | plain {H : ℤ} (h : Approach b true s t k q H) : Return b s t k q H
  | extra {H u v : ℤ} {p : ℕ} (prev : History b true p u v H) (pv : p=1 ∨ p=2)
      (l : b.hit u) (r : b.right v)
      (et : Entry s q.1 (lx s t b.n k q) u p)
      (ft : Entry t (-1-q.2) (ly s t b.n k q) v p)
      (free : -1-q.2 ∉ Bonus.hits t s) : Return b s t k q (H+1)

theorem Return.pay (h : Return b s t k q H) (f : Frame s t b.n b.hit)
    (j : Belongs s t k q) (no : ¬ overlap s t q.1 (-1-q.2)) :
    Done b true s t k q (H+price true s t q) := by
  cases h with
  | plain a => exact a.pay f j no
  | extra g v l r e d free => exact (j.draw f).nextExtra g v l r e d no free

theorem Return.close (h : Return b s t k q H) (f : Frame s t b.n b.hit)
    (j : Belongs s t k q) (high : 5 < H+price true s t q) :
    Earned b (H+price true s t q) := by
  by_cases no : ¬ overlap s t q.1 (-1-q.2)
  · obtain ⟨z⟩ := History.place (h.pay f j no)
    exact z.fold
  cases h with
  | plain a =>
    obtain ⟨z⟩ := a.close f j high
    exact z.fold
  | extra g v l r e d _ => exact (j.draw f).lastExtra g v l r e d (not_not.mp no)

theorem Ended.more (e : Ended b true X Y H) (a : Before s t b.n k q X Y)
    (free : -1-q.2 ∉ Bonus.hits t s) :
    Return b s t k q (H+1) := by
  obtain ⟨x,i,y,j,l,r,p,alt,h⟩ := e
  exact .extra h alt l r ⟨by intro; omega,fun _ => a.1 x i⟩
    ⟨by intro; omega,fun _ => a.2 y j⟩ free

end SquareFold.Sites
