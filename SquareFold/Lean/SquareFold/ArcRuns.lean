module

public import SquareFold.ArcTransfer

/-! Consecutive midpoint ranks with equal center prefixes. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {U V P Q : Finset ℤ}
  {u a c t : ℤ} {n i : ℕ} {v : ℕ → ℤ}

structure Cluster (U V P : Finset ℤ) (a : ℤ) : Prop where
  sub : P ⊆ V
  first : a ∈ P
  lo : ∀ x ∈ P, a ≤ x
  flat : ∀ x ∈ P, ∀ y ∈ U, y < x ↔ y < a

theorem Indexed.at_count (p : Indexed b U V u n v) (m : a ∈ V) :
    v (count V a) = a := by
  have h := Finset.mem_range.mp (count_mem m)
  rw [p.size] at h
  have j := p.mem _ h
  have k := p.rank _ h.le
  rcases lt_trichotomy (v (count V a)) a with e|e|e
  · have := count_lt j e
    omega
  · exact e
  have := count_lt m e
  omega

theorem Indexed.run (p : Indexed b U V u n v) (h : Cluster U V P a)
    (size : i < P.card) :
    count V a + i < n ∧ loadAt U v (count V a + i) = loadAt U v (count V a) := by
  let m := P.max' ⟨a,h.first⟩
  have hm : m ∈ P := P.max'_mem _
  have j := Finset.mem_range.mp (count_mem (h.sub hm))
  rw [p.size] at j
  have l := count_le V (h.lo _ hm)
  have card := p.mid l j
  rw [p.at_count (h.sub h.first),p.at_count (h.sub hm)] at card
  have s : P ⊆ middle V a m := fun x e =>
    Finset.mem_filter.mpr ⟨h.sub e,h.lo _ e,Finset.le_max' _ _ e⟩
  have := Finset.card_le_card s
  have f : front U m = front U a := by
    ext x
    simp only [front, Finset.mem_filter]
    exact and_congr_right fun e => h.flat m hm x e
  have eq : loadAt U v (count V m) = loadAt U v (count V a) := by
    rw [loadAt,loadAt,p.at_count (h.sub h.first),p.at_count (h.sub hm),count,count,f]
  exact ⟨by omega, le_antisymm ((p.mono _ _ (by omega) j.le).trans_eq eq)
    (p.mono _ _ (by omega) (by omega))⟩

theorem Cluster.rolled (p : Frame b U V u) (h : Cluster U V P a)
    (side : ∀ x ∈ P, x < t ↔ a < t) :
    Cluster (turn b U t) (turn b V t) (turn b P t) (roll b.n t a) := by
  refine ⟨Finset.image_mono _ h.sub,Finset.mem_image_of_mem _ h.first,?_,?_⟩
  · intro x m
    obtain ⟨r,i,rfl⟩ := Finset.mem_image.mp m
    have := side _ i
    have := h.lo _ i
    unfold roll
    split_ifs <;> omega
  intro x m y j
  obtain ⟨r,i,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨s,k,rfl⟩ := Finset.mem_image.mp j
  have := side _ i
  have := h.flat r i s k
  have := p.sites _ k
  have := p.tokens _ (h.sub i)
  have := p.tokens _ (h.sub h.first)
  unfold roll
  split_ifs <;> omega

theorem Cluster.lower (h : Cluster U V P a) (k : Cluster U V Q c) (o : Before P Q) :
    P.card ≤ count V c :=
  Finset.card_le_card fun _ i => Finset.mem_filter.mpr ⟨h.sub i,o _ i _ k.first⟩

end SquareFold.Swing.Arcs
