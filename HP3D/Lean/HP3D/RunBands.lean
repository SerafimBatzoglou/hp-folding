module

public import HP3D.RunBids

/-! All 27 availability bands suffice, including the cases of no columns and of limiting unit availability. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical
noncomputable section

def bands (menu : Menu) (t : Line) (start : ℕ) : List Row → Bool
  | [] => false
  | r::l => decide (r.lo = start) && r.ok menu t &&
      (decide (1000 ≤ r.hi) || bands menu t r.hi l)

theorem bands_spec {menu : Menu} {t : Line} {L : Limit} (p : Physical menu L)
    {l : List Row} (ok : bands menu t 0 l = true) : t.claim L.stats ≤ L.Q := by
  obtain ⟨x,h,u⟩ := locate L
  suffices ∀ a : ℕ, (a:ℝ) ≤ x → bands menu t a l = true → t.claim L.stats ≤ L.Q by
    exact this 0 (by simpa using h.1) ok
  clear ok
  induction l with
  | nil => simp [bands]
  | cons r l ih =>
    intro a ha c
    simp only [bands,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at c
    by_cases d : x ≤ r.hi
    · exact Row.valid c.1.2 p (u _ _ (by rwa [c.1.1]) d)
    rcases c.2 with z|w
    · exact False.elim (d (h.2.trans (by exact_mod_cast z)))
    exact ih r.hi (le_of_not_ge d) w

end
end HP3D.Profile.Runs
