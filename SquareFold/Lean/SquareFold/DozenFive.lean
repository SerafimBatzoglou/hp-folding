module

public import SquareFold.GuardCount
public import SquareFold.DozenPeak

/-! The two extreme representatives of a five-midpoint cluster
cannot both be unprotected if only one endpoint is missing. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP SquareFold.Units Large
open Sites (Board)
variable {w : Word} {b : Board w} {U V P K : Finset ℤ} {t a : ℤ}
    {A B D : Finset (Idx w)} {rev : Bool} {v : ℕ → ℤ}

theorem Indexed.guard_zero {n top : ℕ} (p : Indexed b U V a n v)
    (z : Limited b top) (many : top < n) (clear : Clear b.n U K) (first : a ∈ K) :
    Guarded (loadAt U v) n top 0 := by
  apply p.guarded z many
  · rw [p.start]
    exact fun x i => (clear x i a first).2.1
  intro _
  rw [p.last]
  exact fun x i => Or.inl (clear x i a first).2.2.1

theorem Indexed.dozen_extremes (g : Indexed b U V a 16 v)
    (z : Limited b 11) (h : Cluster U V P a) (big : 29 ≤ U.card) :
    P.card ≤ 5 ∧ (5 ≤ P.card → v 4 ∈ P) := by
  have win := g.windows z (by decide)
  have no : loadAt U v 5 ≠ loadAt U v 0 :=
    win.dozenSix (by rw [g.zero,g.total]; omega)
  have sub : P ⊆ middle V (v 0) (v 4) := by
    intro x m
    refine Finset.mem_filter.mpr ⟨h.sub m,by rw [g.start]; exact h.lo x m,?_⟩
    have i := Finset.mem_range.mp (count_mem (h.sub m))
    rw [g.size] at i
    have small : count V x ≤ 4 := by
      by_contra! hi
      apply no
      have e : front U x = front U a := by
        ext y
        simp only [front,Finset.mem_filter]
        exact and_congr_right fun j => h.flat x m y j
      have eq : loadAt U v (count V x) = loadAt U v 0 := by
        rw [loadAt,loadAt,g.at_count (h.sub m),g.start,count,count,e]
      exact le_antisymm ((g.mono 5 _ (by omega) i.le).trans_eq eq) (g.mono _ _ (by decide) (by decide))
    exact (g.at_count (h.sub m)).symm.le.trans (g.le small (by decide))
  have card := g.mid (i := 0) (j := 4) (by decide) (by decide)
  have := Finset.card_le_card sub
  refine ⟨by omega,fun hi => ?_⟩
  rw [Finset.eq_of_subset_of_card_le sub (by omega)]
  exact Finset.mem_filter.mpr ⟨g.mem _ (by decide),g.le (by decide) (by decide),le_rfl⟩

theorem Frame.dozen_size (p : Frame b U V t) (z : Limited b 11)
    (h : Cluster U V P a) (n : V.card = 16) (big : 29 ≤ U.card) :
    P.card ≤ 5 := by
  have i := p.tokens _ (h.sub h.first)
  have r := p.rot i.1 i.2
  have k := h.rolled (t := a) p (fun x m => by have := h.lo x m; omega)
  rw [show roll b.n a a = a by simp [roll]] at k
  have vn : (turn b V a).card = 16 := (p.right.roll_card b.pos (Finset.Subset.refl _) _).trans n
  obtain ⟨v,g⟩ := r.index (k.sub k.first) vn
  have eq : (turn b P a).card = P.card := p.right.roll_card b.pos h.sub _
  have total : (turn b U a).card = U.card := p.left.roll_card b.pos (Finset.Subset.refl _) _
  exact eq ▸ (g.dozen_extremes z k (by omega)).1

theorem Indexed.no_five (g : Indexed b U V a 16 v) (z : Limited b 11)
    (h : Cluster U V P a) (big : 30 ≤ U.card)
    (sub : K ⊆ P) (safe : Clear b.n U K) (bound : 9 ≤ P.card + K.card) : False := by
  obtain ⟨cap,last⟩ := g.dozen_extremes z h (by omega)
  have k := Finset.card_le_card sub
  have last' := last (by omega)
  have zero := g.rank 0 (by decide)
  rw [g.start] at zero
  have e := (g.run (i := 4) h (by omega)).2
  rw [zero,zero_add] at e
  have total : loadAt U v 0 + 30 ≤ loadAt U v 16 := by rw [g.zero,g.total]; omega
  by_cases f : a ∈ K
  · exact (g.guard_zero z (by decide) safe f).five0 total e
  have at4 : v 4 ∈ K := by
    have m : insert a K ⊆ P := Finset.insert_subset h.first sub
    have q := Finset.eq_of_subset_of_card_le m (by rw [Finset.card_insert_of_notMem f]; omega)
    have ne : v 4 ≠ a := by rw [← g.start]; exact (g.lt (by decide) (by decide)).ne'
    exact (Finset.mem_insert.mp (q.symm ▸ last' : v 4 ∈ insert a K)).resolve_left ne
  exact (g.guarded z (by decide) (h := 4) (fun x i => (safe x i _ at4).2.1)
    (fun e => by omega)).five4 total e

end SquareFold.Swing.Arcs
