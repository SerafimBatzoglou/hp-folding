module

public import HP3D.RelaySolo

/-! An exposed exterior token is free when neither a home owner nor the two possible visitors use it. The exchange recipient is unique. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Tier
namespace Relay

variable {s : Slide} {a : Gaps} {r k i l j m n : ℕ} {h : r+s.len ≤ a.length}
  {f : Flags} {t : Tier}

theorem unclaimed (p : Swap.links s k i l j) (e : t ≠ center)
    (d : (Endcap.row h l).free j t)
    (u : ¬(Endcap.row h k).abroad i 0 t)
    (v : ¬(Endcap.row h k).abroad (i+1) (-1) t) (y : color k = color m) :
    ¬Swap.claim h m n (pathAt s l j,t) := by
  rw [Swap.exterior h e]
  rintro ⟨o,_,w⟩
  rcases Line.parts (path_linear s m) w with ⟨x,b,g,c⟩|⟨x,b,g,_,_,c⟩ <;>
    obtain ⟨eq,rfl⟩ := Prod.mk.inj g
  · have z := congrArg Prod.snd eq
    simp only [level_at,Prod.snd_add,add_zero] at z
    obtain rfl := parallel_rows (p.1.symm.trans y) z
    rw [linear_at (path_linear s l) j] at eq
    obtain rfl : (j:ℤ) = x := congrArg Prod.fst (add_left_cancel eq)
    exact Line.free_clear d e c
  have a := p.2.trans eq
  have z := congrArg Prod.snd a
  simp only [level_at,Prod.snd_add,add_left_inj] at z
  obtain rfl := parallel_rows y z
  rw [linear_at (path_linear s k) i,linear_at (path_linear s k) o,add_assoc,add_assoc] at a
  have b : (i:ℤ)+0 = (o:ℤ)+x := congrArg Prod.fst (add_left_cancel a)
  rcases Line.abroad_one c with rfl|rfl
  · exact u (by rwa [show o=i by omega] at c)
  exact v (by rwa [show o=i+1 by omega] at c)

theorem free_exterior (g : Swap.Permits h f) (p : Swap.links s k i l j)
    (hl : l ≤ s.last) (e : t ≠ center) (d : ¬f k i)
    (u : ∀ m n, color k = color m → ¬Swap.claim h m n (pathAt s l j,t)) :
    Available s (Swap.chart h f) k (pathAt s l j,t) := by
  constructor
  · simp only [Allowed,e,ite_false,level_at,p.1,axis_twice]
    exact s.good_level hl
  intro m hm c n b w
  rcases Swap.classify g hm b w with v|⟨a,q,_⟩|⟨_,q⟩
  · exact u m n c v.1
  · obtain ⟨rfl,rfl⟩ := Swap.inject c (add_right_cancel (p.2.trans q))
    exact d a
  exact e (congrArg Prod.snd q)


theorem rebase {q : Token} {b : Chart} (e : q.2 ≠ center)
    (p : color k = color l) (u : Available s b k q) : Available s b l q := by
  refine ⟨?_,fun m g c => u.2 m g (p.trans c)⟩
  simpa [Allowed,e,p] using u.1

end Relay
end
end HP3D.Lower.Patch
