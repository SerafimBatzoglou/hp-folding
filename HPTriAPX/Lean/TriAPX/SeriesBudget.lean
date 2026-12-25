module
public import TriAPX.DiskSeries

/-! A single simultaneous exception set at each level, for the disks
decoded from the actual host word. -/
@[expose] public section
namespace TriAPX.DiskLabels.Series
open Finset
variable {α : Type} [Fintype α] {D : DiskLabels} {B : Triples α}
  (S : D.Series B) (h : Fin D.levels)

def radius (i : Fin (S.count h)) := (S.disk h i).S.R

theorem sized (i : Fin (S.count h)) (large : 10^18*D.error ≤ S.radius h i) :
    (S.item h i).Sized D.error (S.radius h i) := by
  apply (S.disk h i).sized (S.entry h i) _ large
  rw [(S.disk h i).scale]
  exact D.scales.2.2

def missed (f : Fold B.word) : Finset (Fin (S.count h)) := (S.level h).bad f

theorem mass (f : Fold B.word) {n : ℕ} (density : S.count h ≤ 242*n)
    (even : Even (Fintype.card α)) :
    (S.missed h f).card * D.period ≤ 22*(ceiling B.word-f.score)*D.period + 968*n := by
  have g := (S.level h).clause_budget B.spelling.isolated B.spelling.odd B.spelling.tailed density f
  rw [B.loss even,← mul_assoc 11 2 (ceiling B.word-f.score)] at g
  exact g

theorem all_disks (f : Fold B.word) (large : ∀ i, 10^18*D.error ≤ S.radius h i)
    (i : Fin (S.count h)) (m : i ∉ S.missed h f) :
    ∃ P : ContactPair f, (S.item h i).decode B.spelling.isolated f = some P ∧
      (P.circuit.len : ℤ) ≤ 6*S.radius h i+D.error ∧
      3*(S.radius h i)^2-D.error*S.radius h i ≤ (P.circuit.disk.card : ℤ) ∧
      ball (P.circuit.readCenter (S.radius h i))
        (S.radius h i-10000*ceilRoot (D.error*S.radius h i)) ⊆ P.circuit.openSites ∧
      P.circuit.disk ⊆ ball (P.circuit.readCenter (S.radius h i))
        (S.radius h i+16*ceilRoot (D.error*S.radius h i)) := by
  have ok : (S.item h i).good f := by
    have g (L : Level B.word D.period) (j : Fin L.n) (e : j ∉ L.bad f) : (L.item j).good f := by
      by_contra bad
      exact e (mem_filter.mpr ⟨mem_univ _,bad⟩)
    exact g (S.level h) i m
  apply (S.disk h i).disk_of_links (S.entry h i) _ (large i) ok
  rw [(S.disk h i).scale]
  exact D.scales.2.2

theorem disjoint (f : Fold B.word) (large : ∀ i, 10^18*D.error ≤ S.radius h i)
    {i j : Fin (S.count h)} (lt : i.val < j.val)
    {P Q : ContactPair f} (x : (S.item h i).decode B.spelling.isolated f = some P)
    (y : (S.item h j).decode B.spelling.isolated f = some Q) :
    Disjoint P.circuit.disk Q.circuit.disk := by
  have a := (S.item h i).decoded B.spelling.isolated B.spelling.tailed x
  have b := (S.item h j).decoded B.spelling.isolated B.spelling.tailed y
  exact a.apart B.spelling.isolated (S.sized h i (large i)) b (S.sized h j (large j))
    B.spelling.tailed (S.ordered h i j lt)

end TriAPX.DiskLabels.Series
