module

public import FccHP.Frame

/-! A clean bend propagates one step, and hence arbitrarily far down
its axial row as long as the specified local margins remain good. -/
@[expose] public section
namespace FccHP
variable {w : Word} {x y a b z t d v p q : Site}

theorem touch_symm (h : Touch x y) : Touch y x :=
  h.elim (fun e => .inl e.symm) (fun m => .inr (adj_symm m))

theorem touch_shift (x y z : Site) : Touch (x+y) (x+z) ↔ Touch y z := by
  rw [← touch_sub x (x+y) (x+z),add_sub_cancel_left,add_sub_cancel_left]

theorem Tet.touch (h : Tet x y a b) (l : z ∈ ({y,a,b} : Finset Site))
    (r : t ∈ ({y,a,b} : Finset Site)) : Touch z t := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at l r
  rcases l with rfl|rfl|rfl <;> rcases r with rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr h.ya
  · exact Or.inr h.yb
  · exact Or.inr (adj_symm h.ya)
  · exact Or.inl rfl
  · exact Or.inr h.ab
  · exact Or.inr (adj_symm h.yb)
  · exact Or.inr (adj_symm h.ab)
  · exact Or.inl rfl

theorem fan_at (h : z ∈ fan x y) : Touch y z := by
  rcases Finset.mem_insert.mp h with e|a
  · exact .inl e
  · exact .inr (mem_common.mp a).2

theorem Frame.shared_eq (b : Frame d v p q) (x : Site) :
    shared (x+v) (x+p) (x+q) = {x,x+v+d} := by
  have n : ¬ Touch (x+p) (x+q) := fun e => b.separate ((touch_shift x p q).mp e)
  have e : x ≠ x+v+d := by
    intro h
    have e : -v = d := by
      have hd : d = x-(x+v) := (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h.symm))
      rw [hd]; abel
    exact b.orth' (Or.inl e)
  have hp := mem_common.mp (b.between x).2
  have hq := mem_common.mp (b.exchange.between x).2
  have ⟨le,full⟩ := shared_bound hp.1 hq.1 (fun h => n (Or.inl h.symm))
  have lt : (shared (x+v) (x+p) (x+q)).card ≠ 3 := fun h => n (Or.inr (full h))
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact mem_shared.mpr ⟨adj_symm (adj_add b.axis _),
        .inr (adj_symm (adj_add b.up _)),.inr (adj_symm (adj_add b.down _))⟩
    · exact mem_shared.mpr ⟨adj_add b.normal _,.inr (adj_symm hp.2),.inr (adj_symm hq.2)⟩
  · rw [Finset.card_pair e]
    omega

namespace Fold
variable {f : Fold w}

abbrev Same (f : Fold w) (x y : Site) := x ∈ f.black ↔ y ∈ f.black

theorem Clear.separated (g : f.Clear x) (l : z ∈ f.opps x) (r : t ∈ f.opps x)
    (n : ¬ Touch z t) : ∃ y ∈ f.marks x, f.opps x = fan x y := by
  obtain ⟨y,m,h|⟨a,b,d,h⟩|h⟩ := g.types l
  · rw [h,Finset.mem_singleton] at l r
    exact (n (Or.inl (r.trans l.symm))).elim
  · rw [h] at l r
    exact (n (d.touch l r)).elim
  · exact ⟨y,m,h⟩

theorem bend_step (b : Frame d v p q) (g : f.Clear (x+v))
    (h : f.opps x = fan x (x+d)) :
    f.Same x (x+v) ∧ f.opps (x+v) = fan (x+v) (x+v+d) := by
  have e : f.Same x (x+v) := by
    by_contra n
    have o := f.mem_opps.mpr ⟨adj_add b.axis x,n⟩
    rw [h] at o
    exact b.orth ((touch_shift x d v).mp (fan_at o))
  have side {a b' : Site} (c : Frame d v a b') : x+a ∈ f.opps (x+v) := by
    have i : x+a ∈ f.opps x := by rw [h]; exact Finset.mem_insert_of_mem (c.between x).1
    exact f.mem_opps.mpr ⟨(mem_common.mp (c.between x).2).1,
      fun j => (f.mem_opps.mp i).2 (e.trans j)⟩
  have l := side b
  have r := side b.exchange
  obtain ⟨y,m,eq⟩ := g.separated l r (fun t => b.separate ((touch_shift x p q).mp t))
  rw [eq] at l r
  have mem := mem_shared.mpr (show Adj (x+v) y ∧ Touch (x+p) y ∧ Touch (x+q) y from
    ⟨mark_adj m,touch_symm (fan_at l),touch_symm (fan_at r)⟩)
  rw [b.shared_eq] at mem
  rcases Finset.mem_insert.mp mem with hy|hy
  · exact (mark_opp m (hy.symm ▸ e.symm)).elim
  · exact ⟨e,by rw [eq,Finset.mem_singleton.mp hy]⟩

end Fold
end FccHP
