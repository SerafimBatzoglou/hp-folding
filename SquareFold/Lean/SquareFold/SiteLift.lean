module

public import SquareFold.SiteSelection

/-! Lift the representatives of a cut to one interval of actual
backbone indices. Distances in this interval include all skipped
letters and the padding at the word boundary. -/
@[expose] public section
namespace SquareFold.Sites
open SquareHP SquareFold.Units

def axis (A B : Finset ℤ) (n k u : ℤ) :=
  if Cuts.rank A B u < k then u+n else u

variable {s t A B : Finset ℤ} {n k a c u v x y : ℤ} {P : ℤ → Prop}

theorem axis_less (i : u ∈ A ∪ B) (j : v ∈ A ∪ B)
    (space : u-v < n ∧ v-u < n) (q : Cuts.pos A B k u < Cuts.pos A B k v) :
    axis A B n k u < axis A B n k v ∧
    (axis A B n k v-axis A B n k u = v-u ∨
     axis A B n k v-axis A B n k u = v-u+n) ∧
    axis A B n k v-axis A B n k u < n := by
  have := Cuts.rank_bounds i
  have := Cuts.rank_bounds j
  unfold Cuts.pos at q
  unfold axis
  rcases lt_trichotomy u v with lt|rfl|gt
  · have := Cuts.rank_lt i lt
    split_ifs at * <;> omega
  · omega
  have := Cuts.rank_lt j gt
  split_ifs at * <;> omega

def left (s t : Finset ℤ) (n k a : ℤ) := axis (heads s) (reflect (-1) (heads t)) n k a
def right (s t : Finset ℤ) (n k c : ℤ) := -1-axis (heads s) (reflect (-1) (heads t)) n k (-1-c)

theorem Head.move (a₀ : Head s t a x P) (h : ∀ i, P (x+i) → P (u+i)) :
    Head s t a u P := by
  refine ⟨a₀.head,by simpa using h 0 (by simpa using a₀.start),fun m => h _ (a₀.mate m),?_,
    fun m => h _ (a₀.back m)⟩
  intro m
  simpa only [sub_eq_add_neg] using h (-1) (by simpa only [sub_eq_add_neg] using a₀.front m)

namespace Frame
variable {w : Word} {b : Board w}

theorem left_head (f : Frame s t n P) (k : ℤ) (h : a ∈ heads s) :
    Head s t a (left s t n k a) P := by
  apply (f.at_head h).move
  intro i m
  unfold left axis
  split
  · rw [show a+n+i=a+i+n by omega,f.shift]
    exact m
  exact m

theorem right_head (f : Frame s t n P) (k : ℤ) (h : c ∈ heads t) :
    Head t s c (right s t n k c) (fun i => P (-1-i)) := by
  apply (f.swap.at_head h).move
  intro i m
  unfold right axis
  split
  · rw [show -1-(-1-(-1-c+n)+i)= -1-(c+i)+n by omega,f.shift]
    exact m
  rw [show -1-(-1-c)=c by omega]
  exact m

theorem mem_right (h : c ∈ heads t) : -1-c ∈ reflect (-1) (heads t) := by
  rwa [reflected,show -1-(-1-c)=c by omega]

theorem matched (f : Frame s t b.n b.hit) (hx : a ∈ heads s) (hy : c ∈ heads t)
    (eq : Cuts.label (heads s) (reflect (-1) (heads t)) (a,-1-c)=k) :
    Match b s t a c (left s t b.n k a) (right s t b.n k c) := by
  have l := head_mem hx
  have r := head_mem hy
  have L : a ∈ carrier s t := carrier_iff.mpr (Or.inl l)
  have R : -1-c ∈ carrier s t := other_iff.mpr (carrier_iff.mpr (Or.inl r))
  have upper := f.spread _ R _ L
  have lower := f.spread _ L _ R
  have ends := f.spread _ (carrier_iff.mpr (Or.inl (tip_mem hx))) _
    (other_iff.mpr (carrier_iff.mpr (Or.inl (tip_mem hy))))
  have h := Cuts.fits f.apart hx (mem_right hy)
  rw [eq] at h
  have sep := h.left.2.trans_le h.right.1
  obtain ⟨lo,ch,hi⟩ := axis_less (n := b.n) (Finset.mem_union_left _ hx)
    (Finset.mem_union_right _ (mem_right hy)) (by omega) sep
  have par := f.opposite l r
  have := f.even
  refine ⟨f.left_head k hx,f.right_head k hy,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [gap,left,right] at *; omega

end Frame
end SquareFold.Sites
