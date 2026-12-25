module

public import HP3D.SixShell

/-! Complete either normalized half from a chain of all its rows. The final descent makes the endpoint extremal even after the two halves are combined. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts
noncomputable section
namespace Pads

variable {w n : ℕ} {r f : Bool} {v : Cell} {p q : Tip} {m : ℕ}

theorem end_bounds (d : 0 < n) (g : q.space ⊆ shell w n f) (a : n ≤ m)
    (e : v ∈ (entry w f).space ∪ shell w n f ∪ q.exitSet r m) :
    safe w f v ∧ q.z-m ≤ v 2 ∧ (if f then v 2 < n else v 2 ≤ 0) := by
  have j := g (q.top (show q.finish ∈ Face.top q.edge 2 q.z from ⟨rfl,le_rfl,rfl⟩))
  have k (u : v ∈ shell w n f) :
      safe w f v ∧ q.z-m ≤ v 2 ∧ (if f then v 2 < n else v 2 ≤ 0) := by
    cases f <;> simp [shell,Prism.sign,Tip.finish,safe] at u j ⊢ <;> omega
  rcases e with (h|h)|(h|h)|h
  · have t := entry_ray h
    cases f <;> simp [shell,Prism.sign,Tip.finish,safe,outside] at t j ⊢ <;> omega
  · exact k h
  · exact k (g h)
  · cases f <;> simp [shell,Prism.sign,Tip.finish,safe,segmentX] at h j ⊢ <;> omega
  cases f <;> simp [shell,Prism.sign,Tip.finish,safe,below] at h j ⊢ <;> omega

theorem close {b t u : Gaps} {j k : ℕ} {s : Set Cell} {A : Finset Site}
    (h : Chain t s p q k A A j) (g : s ⊆ shell w n f) (d : 0 < n)
    (y : p.edge=boundary w (!f)) (z : p.z=0) (e : q.edge=boundary w r)
    (zq : q.z≠0) (q₀ : 0 ≤ q.x) (q₁ : q.x < w)
    (l : 2+p.cost < Lower.span b) (a : q.cost+2+n ≤ Lower.span u) :
    Half n f (b++t++u) (9+k+4) ((Prism.place w f).carry A) j := by
  obtain ⟨s',i,c,o,b'⟩ := h.use
  have p' := h.first.trans g
  have t' := h.last.trans g
  let m := Lower.span u-q.cost-2
  have b₀ : n ≤ m := by unfold m; omega
  have init := Tip.bridge (initial y z) (Disjoint.mono_right p' (apart ..))
    (w:=b) (by rw [entry_cost]; exact l) A
  have r₁ := init.join c (by
    rintro v (r|r) t
    · exact (Set.disjoint_left.mp (apart ..) r (g (i t))).elim
    exact o _ t r)
  have ext := Tip.leave (last_side e q₀ q₁) m
  rw [show q.cost+2+m=Lower.span u by unfold m; omega] at ext
  have x := keep ((endpoints u ext).mono (Set.Subset.refl _) le_rfl (empty_subset _)) A
  have r₂ := r₁.join x (by
    rintro v ((r|r)|r) t
    · exact (Set.disjoint_left.mp (exit_apart e zq t') r t).elim
    · exact (Set.disjoint_left.mp h.separate r (escape e t (p' r))).elim
    exact b' _ r (escape e t (g (i r))))
  rw [empty_union,union_empty,zero_add,add_zero] at r₂
  apply make_half r₂
  · have j := t' (q.top (show q.finish ∈ Face.top q.edge 2 q.z from ⟨rfl,le_rfl,rfl⟩))
    cases f <;> simp [shell,Prism.sign,Tip.finish] at j ⊢ <;> omega
  intro v t
  apply end_bounds d t' b₀
  rcases t with ((r|r)|r)|r
  · exact .inl (.inl r)
  · exact .inl (.inr (p' r))
  · exact .inl (.inr (g (i r)))
  exact .inr r

end Pads
end

end Tiles

end HP3D.Profile.Runs
