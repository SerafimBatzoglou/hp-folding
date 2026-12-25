module

public import SquareFold.SwingCut

/-! On the lifted line, U contains all X centers outside a final
group R. The Y midpoints V come before R. Use only the Y midpoints
strictly outside the chosen interval of X centers. -/
@[expose] public section
namespace SquareFold.Swing.Window
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {T U V R : Finset ℤ} {i j : ℕ}

structure Setup (b : Board w) (T U V R : Finset ℤ) : Prop where
  tight : Tight b.n T
  rest : Group b T true U
  mids : Group b T false V
  ends : Group b T true R
  uv : Disjoint U V
  ur : Before U R
  vr : Before V R

def rank (V : Finset ℤ) (x : ℤ) := (front V x).card

def band (U V : Finset ℤ) (i j : ℕ) := U.filter fun x => i ≤ rank V x ∧ rank V x < j

theorem Setup.ordered (h : Setup b T U V R) (ne : (band U V i j).Nonempty) :
    ∃ L H, Four b false T L (band U V i j) H R ∧ i ≤ L.card ∧ V.card+1 ≤ H.card+j := by
  let S := band U V i j
  let x := S.min' ne
  let y := S.max' ne
  have a : x ∈ S := S.min'_mem ne
  have c : y ∈ S := S.max'_mem ne
  have lo : ∀ z ∈ S, x ≤ z := fun z m => S.min'_le z m
  have hi : ∀ z ∈ S, z ≤ y := fun z m => S.le_max' z m
  have xy := hi x a
  have left : i ≤ (front V x).card := (Finset.mem_filter.mp a).2.1
  have right : (front V y).card < j := (Finset.mem_filter.mp c).2.2
  have no : y ∉ V := Finset.disjoint_left.mp h.uv (Finset.mem_filter.mp c).1
  have l : front V x ⊆ V := Finset.filter_subset _ _
  have r : back V y ⊆ V := Finset.filter_subset _ _
  have k : S ⊆ U := Finset.filter_subset _ _
  refine ⟨front V x,back V y,⟨h.tight,h.mids.restrict l,h.rest.restrict k,
    h.mids.restrict r,h.ends,?_,?_,?_,?_,?_,?_⟩,left,by have := split_card V y; omega⟩
  · exact fun _ p _ q => lt_of_lt_of_le (Finset.mem_filter.mp p).2 (lo _ q)
  · intro z p t q
    have p' : z < x := (Finset.mem_filter.mp p).2
    have q' : ¬ t < y := (Finset.mem_filter.mp q).2
    omega
  · exact fun _ m => h.vr _ (l m)
  · intro z p t q
    have a' := hi z p
    have b' : ¬ t < y := (Finset.mem_filter.mp q).2
    have c' : t ≠ y := fun e => no (e ▸ r q)
    omega
  · exact fun _ m => h.ur _ (k m)
  exact fun _ m => h.vr _ (r m)

theorem Setup.end_cap (h : Setup b T U V R) (many : 21 ≤ V.card) :
    ∃ f : Fold w, paid f b.sites < 41 → R.card ≤ 20 := by
  obtain ⟨f,a⟩ := pay (fun _ i => valid h.tight h.mids h.ends h.vr i)
    (Swing.ordered h.tight h.mids h.ends)
  rw [size] at a
  exact ⟨f,by omega⟩

end SquareFold.Swing.Window
