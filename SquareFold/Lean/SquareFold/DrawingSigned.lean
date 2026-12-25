module

public import SquareFold.DrawingMiddle
public import SquareFold.DrawingTall
public import SquareFold.DrawingZig

/-! Every entry of the signed horizontal table has a paid route
on the stated marked endpoints. -/
@[expose] public section
namespace SquareFold.Drawing

theorem signed {x y : Replay.Gaps} {d e R v : ℤ} {f g : ℕ} {M : ℤ → Prop}
    (a : Marked (Replay.ends x) d M) (b : Marked (Replay.ends y) e (fun i => M (R-i)))
    (room : d+e < R) (hf : flat f)
    (option : (g,v) ∈ Replay.horizontal x y f) : Produces f g d e R M v := by
  simp only [Replay.horizontal,List.mem_append] at option
  rcases option with ((s|s)|s)|s
  · split at s
    · rename_i h
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp s)
      exact marked_tall a b room hf h.1 h.2
    simp at s
  · split at s
    · rename_i h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp s)
      exact marked_right a b room hf h.1 (h.2.imp_right (fun q => beq_iff_eq.mp q))
    simp at s
  · split at s
    · rename_i h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp s)
      exact marked_left a b room hf (beq_iff_eq.mp h.1) h.2
    simp at s
  obtain ⟨p,lp,hs⟩ := List.mem_flatMap.mp s
  obtain ⟨q,rp,u⟩ := List.mem_map.mp hs
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj u.symm
  exact marked_middle a b room hf lp rp

end SquareFold.Drawing
