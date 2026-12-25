module

public import FccHP.Bend

/-! Finite axial rows. A row of n+1 paired points determines a neighboring
row of n paired points, with a single choice of displacement for the whole row. -/
@[expose] public section
namespace FccHP.Fold

variable {w : Word} {f : Fold w} {x y t d v p q : Site} {n : ℕ}

def Row (f : Fold w) (base x d v : Site) (n : ℕ) :=
  ∀ i : ℕ, i ≤ n → f.Same base (x+i • v) ∧ f.Opp base (x+i • v+d)

theorem bend_run (b : Frame d v p q) (h : f.opps x = fan x (x+d))
    (g : ∀ i : ℕ, i ≤ n → f.Clear (x+i • v)) :
    f.Same x (x+n • v) ∧ f.opps (x+n • v) = fan (x+n • v) (x+n • v+d) := by
  induction n with
  | zero =>
    rw [zero_nsmul,add_zero]
    exact ⟨Iff.rfl,h⟩
  | succ k ih =>
    obtain ⟨e,l⟩ := ih (fun i a => g i (by omega))
    have g' := g (k+1) (by omega)
    rw [succ_nsmul,← add_assoc] at g' ⊢
    obtain ⟨s,m⟩ := bend_step b g' l
    exact ⟨e.trans s,m⟩

theorem bend_row (b : Frame d v p q) (h : f.opps x = fan x (x+d))
    (g : ∀ i : ℕ, i ≤ n → f.Clear (x+i • v)) : f.Row x x d v n := by
  intro i a
  obtain ⟨e,l⟩ := bend_run (n := i) b h (fun j hj => g j (by omega))
  have o : x+i • v+d ∈ f.opps (x+i • v) := by rw [l]; exact Finset.mem_insert_self _ _
  exact ⟨e,fun s => (f.mem_opps.mp o).2 (e.symm.trans s)⟩

theorem Opp.same_other (l : f.Opp x y) (r : f.Opp x t) : f.Same y t := by
  by_contra h
  exact l.not_both r h

theorem Clear.uniform (g : f.Clear x) (b : Frame d v p q) (e : f.Opp x (x+d)) :
    f.Same (x+p) (x+p-v) := by
  have h := b.upper x
  by_contra a
  exact no_balanced h g.near (g.at_adj h.xy) (g.at_adj h.xa) (g.at_adj h.xb) e a

theorem Row.uniform (b : Frame d v p q) (r : f.Row y x d v n)
    (g : ∀ i : ℕ, i ≤ n → f.Clear (x+i • v)) :
    ∀ i : ℕ, i ≤ n → f.Same (x+p) (x+i • v+p) := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [zero_nsmul,add_zero]
  | succ i ih =>
    intro le
    obtain ⟨l,h⟩ := r (i+1) le
    have op : f.Opp (x+(i+1) • v) (x+(i+1) • v+d) := fun j => h (l.trans j)
    have e := (g _ le).uniform b op
    rw [show x+(i+1) • v+p-v = x+i • v+p by rw [succ_nsmul]; abel] at e
    exact (ih (by omega)).trans e.symm

theorem Row.advance (b : Frame d v p q) (r : f.Row y x d v (n+1))
    (g : ∀ i : ℕ, i ≤ n+1 → f.Clear (x+i • v))
    (g' : ∀ i : ℕ, i ≤ n → f.Clear (x+i • v+p)) :
    f.Row y (x+p) d v n ∨ f.Row y (x+p-d) d v n := by
  have e := r.uniform b g
  by_cases s : f.Same y (x+p)
  · left
    intro i le
    have a := s.trans (e i (by omega))
    have l := (r i (by omega)).2
    have u := (r (i+1) (by omega)).2
    rw [succ_nsmul,← add_assoc] at u
    have op := (g' i le).pair (b.outer (x+i • v))
      (fun j => l (a.trans j)) (fun j => u (a.trans j))
    rw [show x+p+i • v = x+i • v+p by abel]
    exact ⟨a,fun j => op (a.symm.trans j)⟩
  · right
    intro i le
    have a : f.Opp y (x+i • v+p) := fun j => s (j.trans (e i (by omega)).symm)
    have l := (r i (by omega)).1
    have u := (r (i+1) (by omega)).1
    rw [succ_nsmul,← add_assoc] at u
    have op := (g' i le).pair (b.inner (x+i • v))
      (fun j => a (l.trans j.symm)) (fun j => a (u.trans j.symm))
    rw [show x+p-d+i • v = x+i • v+p-d by abel, sub_add_cancel]
    exact ⟨(f.opp_symm a).same_other op,a⟩

end FccHP.Fold
