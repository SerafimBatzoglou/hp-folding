module

public import SquareFold.SitePrefix

/-! Sum the actual pair prices and any extra charges placed at the
opening and after matched pairs. The geometry of each extra block is
local to one interval between consecutive pairs or to a free end. -/
@[expose] public section
namespace SquareFold.Sites
open SquareHP Drawing SquareFold.Units

structure Bridges {w : Word} (b : Board w) (m : Bool) (s t : Finset ℤ)
    (k start : ℤ) (post : ℤ × ℤ → ℤ) : Prop where
  empty : fiber s t k = ∅ → 5 < start → Nonempty (Placement b.sites m start)
  first : ∀ q, Belongs s t k q → Earliest s t k q → Approach b m s t k q start
  between : ∀ p q, Adjacent s t k p q → ∀ H, Done b m s t k p H →
    Approach b m s t k q (H+post p)
  last : ∀ q, Belongs s t k q → Latest s t k q → ∀ H, Approach b m s t k q H →
    5 < H+price m s t q+post q → Nonempty (Placement b.sites m (H+price m s t q+post q))

variable {w : Word} {b : Board w} {m : Bool} {s t : Finset ℤ} {k start : ℤ}
  {post : ℤ × ℤ → ℤ} {q : ℤ × ℤ}

def account (m : Bool) (s t : Finset ℤ) (post : ℤ × ℤ → ℤ) (q : ℤ × ℤ) :=
  price m s t q + post q

theorem Bridges.trace (g : Bridges b m s t k start post) (f : Frame s t b.n b.hit)
    (U : Finset (ℤ × ℤ)) (h : Prefix s t k U q) :
    Approach b m s t k q (start+∑ p ∈ U.erase q, account m s t post p) := by
  induction U using Finset.strongInductionOn generalizing q with
  | _ U ih =>
    by_cases e : (U.erase q).Nonempty
    · obtain ⟨p,u,a⟩ := h.peel f e
      have prev := ih _ (Finset.erase_ssubset h.mem) u
      have r := prev.pay f u.last (u.last.room h.last f a.lt)
      have z := g.between p q a _ r
      rw [← Finset.sum_erase_add _ _ u.mem,account,← add_assoc,← add_assoc]
      exact z
    have d := Finset.not_nonempty_iff_eq_empty.mp e
    rw [d,Finset.sum_empty,add_zero]
    exact g.first q h.last (h.first d)

def total (m : Bool) (s t : Finset ℤ) (k start : ℤ) (post : ℤ × ℤ → ℤ) :=
  start + ∑ p ∈ fiber s t k, account m s t post p

theorem Bridges.place (g : Bridges b m s t k start post) (f : Frame s t b.n b.hit)
    (high : 5 < total m s t k start post) :
    Nonempty (Placement b.sites m (total m s t k start post)) := by
  unfold total at *
  by_cases e : (fiber s t k).Nonempty
  · obtain ⟨q,h,d⟩ := Prefix.full e
    have z := g.trace f _ h
    rw [← Finset.sum_erase_add _ _ h.mem,account,← add_assoc,← add_assoc] at high ⊢
    exact g.last q h.last d _ z high
  have d := Finset.not_nonempty_iff_eq_empty.mp e
  rw [d,Finset.sum_empty,add_zero] at high ⊢
  exact g.empty d high

theorem direct (m : Bool) (k : ℤ) (f : Frame s t b.n b.hit) :
    Bridges b m s t k 0 (fun _ => 0) where
  empty _ h := by omega
  first _ i a := .start ((i.opens f).mpr a)
  between _ _ a H g := by rw [add_zero]; exact a.direct f g
  last _ i _ H g h := by
    rw [add_zero] at h ⊢
    exact g.close f i h

theorem base_placement (f : Frame s t b.n b.hit)
    (h : 5 < ∑ p ∈ fiber s t k, price m s t p) :
    Nonempty (Placement b.sites m (∑ p ∈ fiber s t k, price m s t p)) := by
  have e : total m s t k 0 (fun _ => 0) = ∑ p ∈ fiber s t k, price m s t p := by
    simp only [total,account,add_zero,zero_add]
  rw [← e] at h ⊢
  exact (direct m k f).place f h

end SquareFold.Sites
