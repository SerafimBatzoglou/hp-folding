module
public import TriAPX.Anchor

/-! A wall indexed in backbone order, and the corresponding insert
list indexed in reverse backbone order. Label equality can occur at
different indices. No pairing information is assumed. -/
@[expose] public section
namespace TriAPX
open Finset

structure Wall (w : Word) where
  front : Bool
  n : ℕ
  base : ℕ
  wall : ℕ → Idx w
  copy : ℕ → Idx w
  x : ℕ → ℤ
  marked : ∀ i < n, wall i ∈ markers w
  copied : ∀ i < n, copy i ∈ markers w
  rising : ∀ i < n, ∀ j < n, i < j → (wall i).val < (wall j).val
  falling : ∀ i < n, ∀ j < n, i < j → (copy j).val < (copy i).val
  label : ∀ i < n, (block w (wall i)).card = 2*Code.labels base n i+1
  duplicate : ∀ i < n, (block w (copy i)).card = 2*Code.labels base n i+1
  reserved : ∀ i < n, ∀ m ∈ markers w, (block w (wall i)).card = (block w m).card →
    (∃ j < n, wall j = m) ∨ (∃ j < n, copy j = m)

namespace Wall
variable {w : Word} {f : Fold w} (W : Wall w)

structure Fits (D : RoofData f) (E R : ℤ) : Prop where
  zone : ∀ i < W.n, target R (W.x i)
  spaced : ∀ i < W.n, ∀ j < W.n, i ≠ j → 200*E ≤ |W.x i-W.x j|
  timed : ∀ i < W.n, ∀ j ∈ block w (W.wall i), D.WallTime W.front j (W.x i) E
  inner : ∀ i < W.n, ∀ j ∈ block w (W.copy i), D.pair.b.1 < j ∧ j < D.pair.a.2

def sites := (range W.n).image W.wall
def omitted (f : Fold w) := W.sites \ f.scan.biUnion roots

def outerEnd (a : Edge w) := if W.front then a.1 else a.2
def innerEnd (a : Edge w) := if W.front then a.2 else a.1

def links (f : Fold w) (i j : ℕ) :=
  f.scan.filter fun a => root w (W.outerEnd a) = W.wall i ∧ root w (W.innerEnd a) = W.copy j

def pairs (f : Fold w) : Pairs :=
  (range W.n ×ˢ range W.n).filter fun p => (W.links f p.1 p.2).Nonempty

theorem paired {i j : ℕ} : (i,j) ∈ W.pairs f ↔
    i < W.n ∧ j < W.n ∧ (W.links f i j).Nonempty := by
  simp only [pairs,mem_filter,mem_product,mem_range,and_assoc]

theorem wall_inj {i j : ℕ} (a : i < W.n) (b : j < W.n)
    (eq : W.wall i = W.wall j) : i = j := by
  rcases lt_trichotomy i j with l|r|l
  · exact ((W.rising _ a _ b l).ne (congrArg Fin.val eq)).elim
  · exact r
  exact ((W.rising _ b _ a l).ne (congrArg Fin.val eq.symm)).elim

theorem copy_inj {i j : ℕ} (a : i < W.n) (b : j < W.n)
    (eq : W.copy i = W.copy j) : i = j := by
  rcases lt_trichotomy i j with l|r|l
  · exact ((W.falling _ a _ b l).ne (congrArg Fin.val eq.symm)).elim
  · exact r
  exact ((W.falling _ b _ a l).ne (congrArg Fin.val eq)).elim

theorem count : W.sites.card = W.n := by
  rw [sites,card_image_iff.mpr,card_range]
  exact fun _ a _ b => W.wall_inj (mem_range.mp a) (mem_range.mp b)

theorem link_info {i j : ℕ} {a : Edge w} (m : a ∈ W.links f i j) :
    a ∈ f.scan ∧ W.outerEnd a ∈ block w (W.wall i) ∧ W.innerEnd a ∈ block w (W.copy j) ∧
    Adj (f.pos (W.outerEnd a)) (f.pos (W.innerEnd a)) ∧
    (block w (W.wall i)).card = (block w (W.copy j)).card := by
  obtain ⟨ha,x,y⟩ := mem_filter.mp m
  obtain ⟨ct,_,_,len⟩ := f.scanned ha
  obtain ⟨u,v,e,_⟩ := (f.mem_contacts (i := a.1) (j := a.2)).mp ct
  refine ⟨ha,mem_filter.mpr ⟨?_,x⟩,mem_filter.mpr ⟨?_,y⟩,?_,?_⟩
  · unfold outerEnd; split <;> exact mem_hs.mpr (by assumption)
  · unfold innerEnd; split <;> exact mem_hs.mpr (by assumption)
  · unfold outerEnd innerEnd; split
    · exact e
    exact e.symm
  rw [←x,←y]
  unfold outerEnd innerEnd
  split
  · exact len
  exact len.symm

end Wall
end TriAPX
