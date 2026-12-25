module

public import SquareFold.Bonds
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith

/-! The row and column bound for the full H occupancy set. -/
@[expose] public section
namespace SquareFold
open SquareHP

variable {w : Word}

/-- Lower-coordinate endpoints of all possible edges in one axis. -/
def sources (w : Word) (row col : Idx w → ℤ) :=
  (hs w).filter fun i => ∃ j ∈ hs w, row i = row j ∧ col i < col j

theorem count_sources (row col : Idx w → ℤ) :
    (sources w row col).card + ((hs w).image row).card ≤ (hs w).card := by
  let s := hs w \ sources w row col
  have cover : (hs w).image row ⊆ s.image row := by
    intro y hy
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp hy
    let fiber := (hs w).filter fun j => row j = y
    have inhabited : fiber.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,eq⟩⟩
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image fiber col inhabited
    obtain ⟨hj',ej⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_image.mpr ⟨j,Finset.mem_sdiff.mpr ⟨hj',?_⟩,ej⟩
    intro bad
    obtain ⟨_,k,hk,ek,lt⟩ := Finset.mem_filter.mp bad
    exact lt.not_ge (hmax k (Finset.mem_filter.mpr ⟨hk,ek.symm.trans ej⟩))
  have h : ((hs w).image row).card ≤ s.card :=
    (Finset.card_le_card cover).trans Finset.card_image_le
  have e : s.card + (sources w row col).card = (hs w).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  omega

def lesser (col : Idx w → ℤ) (p : Idx w × Idx w) :=
  if col p.1 < col p.2 then p.1 else p.2

/-- Endpoint orientation by color avoids double counting even when
the edge runs opposite to the order of the word. -/
theorem axis_bound (row col : Idx w → ℤ)
    (inj : ∀ i j, row i = row j → col i = col j → i=j)
    (es : Finset (Idx w × Idx w))
    (sub : es ⊆ cross w)
    (axis : ∀ p ∈ es, row p.1 = row p.2 ∧
      (col p.1+1=col p.2 ∨ col p.2+1=col p.1)) :
    es.card + ((hs w).image row).card ≤ (hs w).card := by
  suffices h : es.card ≤ (sources w row col).card from
    le_trans (Nat.add_le_add_right h _) (count_sources row col)
  apply Finset.card_le_card_of_injOn (lesser col)
  · intro p hp
    obtain ⟨a,b⟩ := Finset.mem_product.mp (sub hp)
    have ha := (mem_side.mp a).1
    have hb := (mem_side.mp b).1
    obtain ⟨r,d⟩ := axis p hp
    change lesser col p ∈ sources w row col
    unfold lesser
    split
    · exact Finset.mem_filter.mpr ⟨ha,p.2,hb,r,by omega⟩
    · exact Finset.mem_filter.mpr ⟨hb,p.1,ha,r.symm,by omega⟩
  · intro p hp q hq eq
    obtain ⟨ap,bp⟩ := Finset.mem_product.mp (sub hp)
    obtain ⟨aq,bq⟩ := Finset.mem_product.mp (sub hq)
    obtain ⟨rp,dp⟩ := axis p hp
    obtain ⟨rq,dq⟩ := axis q hq
    unfold lesser at eq
    split_ifs at eq
    · have er := congrArg row eq
      have ec := congrArg col eq
      exact Prod.ext eq (inj _ _ (by omega) (by omega))
    · exact False.elim (Finset.disjoint_left.mp (disjoint_side w true) ap (eq.symm ▸ bq))
    · exact False.elim (Finset.disjoint_left.mp (disjoint_side w true) aq (eq ▸ bp))
    · have er := congrArg row eq
      have ec := congrArg col eq
      exact Prod.ext (inj _ _ (by omega) (by omega)) eq

theorem grid_bound (f : Fold w) :
    ∃ r s : ℕ, (hs w).card ≤ r*s ∧
       f.score + (bonds w).card + r + s ≤ 2*(hs w).card := by
  let X := fun i => (f.pos i).1
  let Y := fun i => (f.pos i).2
  let hor := fun p : Idx w × Idx w => Y p.1=Y p.2
  let rows := (hs w).image Y
  let cols := (hs w).image X
  refine ⟨rows.card,cols.card,?_,?_⟩
  · rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun i => (Y i,X i))
    · intro i hi
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Y hi,Finset.mem_image_of_mem X hi⟩
    · intro i _ j _ e
      exact f.unique (Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e))
  have axis (p : Idx w × Idx w) (hp : p ∈ touching f) :
      (Y p.1=Y p.2 ∧ (X p.1+1=X p.2 ∨ X p.2+1=X p.1)) ∨
      (X p.1=X p.2 ∧ (Y p.1+1=Y p.2 ∨ Y p.2+1=Y p.1)) := by
    have a := (Finset.mem_filter.mp hp).2
    simp only [Adj,dirs,Finset.mem_insert,Finset.mem_singleton,Prod.ext_iff,
      Prod.fst_sub,Prod.snd_sub] at a
    unfold X Y
    omega
  have sub := Finset.filter_subset (fun ij => Adj (f.pos ij.1) (f.pos ij.2)) (cross w)
  have a := axis_bound Y X (fun _ _ er ec => f.unique (Prod.ext ec er))
    ((touching f).filter hor) ((Finset.filter_subset _ _).trans sub) (by
      intro p hp
      obtain ⟨hp,ex⟩ := Finset.mem_filter.mp hp
      have := axis p hp
      unfold hor at ex
      omega)
  have b := axis_bound X Y (fun _ _ er ec => f.unique (Prod.ext er ec))
    ((touching f).filter (fun p => ¬hor p)) ((Finset.filter_subset _ _).trans sub) (by
      intro p hp
      obtain ⟨hp,ex⟩ := Finset.mem_filter.mp hp
      exact (axis p hp).resolve_left (fun q => ex q.1))
  have total := Finset.card_filter_add_card_filter_not (s := touching f) hor
  rw [touching_card] at total
  unfold rows cols
  omega

/-- Least b with b² ≥ 4n, including the empty case. -/
def rim (n : ℕ) := if n=0 then 0 else Nat.sqrt (4*n-1)+1

theorem rim_le (n b : ℕ) : rim n ≤ b ↔ 4*n ≤ b*b := by
  unfold rim
  split
  · omega
  rw [← Nat.lt_iff_add_one_le, Nat.sqrt_lt]
  omega

theorem perimeter (f : Fold w) :
    f.score + (bonds w).card + rim (hs w).card ≤ 2*(hs w).card := by
  obtain ⟨r,s,prod,h⟩ := grid_bound f
  have pr : rim (hs w).card ≤ r+s := by
    rw [rim_le]
    nlinarith [sq_nonneg ((r:ℤ)-s)]
  omega

/-- Input m is the minority population, j the majority excess (0 or 1
in the intended use). The number u can underestimate the unit gaps. -/
def adjusted (m j u : ℕ) :=
  let n := 2*m+j
  min (2*m+1+j) (min (m*(m+j)-u) (2*n-rim n-u))

theorem adjustment (f : Fold w) {j u : ℕ} (hj : hi w = lo w + j)
    (hu : u ≤ (bonds w).card) : f.score ≤ adjusted (lo w) j u := by
  have p := perimeter f
  have x := cross_bound f
  have c := capacity f
  rw [show (hs w).card = 2*lo w+j by rw [h_total,hj]; omega] at p
  rw [hj] at x
  simp only [adjusted]
  unfold cap at c
  split at c <;> omega

theorem adjusted_target (f g : Fold w) {j u : ℕ} (hj : hi w = lo w + j)
    (hu : u ≤ (bonds w).card)
    (h : (3*adjusted (lo w) j u + 7)/8 ≤ g.score) :
    3*f.score ≤ 8*g.score := by
  have := adjustment f hj hu
  omega

end SquareFold
