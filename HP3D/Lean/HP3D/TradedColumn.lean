module

public import HP3D.Claims

/-! The single owns its base, and the rest of its column is wholly unclaimed when the partner does not lift. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Mode Tier
namespace Swap
variable {s : Slide} {a : Gaps} {r k l i j : ℕ} {x u : ℤ} {t : Tier} {q : Token}

variable {w : Line} (h : r+s.len ≤ a.length)

theorem empty_at_home (l : j < w.n) (d : w.job j = .one .one) : ¬w.home i j top := by
  have u := (w.active j).mp (by simp [d])
  have r : j < w.a.length := l
  have v : Scan.gap w.a j = 1 := by
    rcases w.plan.progress _ r (by simp [d]) with ⟨_,eq,a,_⟩|⟨_,eq,_⟩
    · rw [d] at eq
      cases eq
      simpa [Scan.gap,r] using (show w.a[j] = 1 from a)
    rw [d] at eq
    contradiction
  rintro (⟨f,_⟩|⟨_,_,⟨p,_,_,m⟩|⟨p,_,t,k⟩⟩)
  · contradiction
  · rw [show i=j by omega] at m
    simp [u,v] at m
  have q : j < (requests w.a w.m).length := by simpa
  have b := w.alloc.available i t k j q p.symm
  rw [requests_get] at b
  simp [Scan.gap,r] at v
  split at b <;> omega

theorem no_top {m n : ℕ} (c : color k = color l)
    (a : (Endcap.row h k).job i = .two .skip)
    (d : (Endcap.row h k).mode (i+1) ≠ lifted)
    (rj : j < (Endcap.row h l).n) (e : (Endcap.row h l).job j = .one .one)
    (p : pathAt s k i+(0,1) = pathAt s l j) (y : color k = color m) :
    ¬claim h m n (pathAt s l j,top) := by
  rw [exterior h (by simp)]
  rintro ⟨o,_,w⟩
  rcases Line.parts (path_linear s m) w with ⟨x,t,g,v⟩|⟨x,t,g,_,_,v⟩ <;>
    obtain ⟨eq,rfl⟩ := Prod.mk.inj g
  · have z := congrArg Prod.snd eq
    simp only [level_at,Prod.snd_add,add_zero] at z
    obtain rfl := parallel_rows (c.symm.trans y) z
    rw [linear_at (path_linear s l) j] at eq
    obtain rfl : (j:ℤ) = x := congrArg Prod.fst (add_left_cancel eq)
    exact empty_at_home rj e v
  have r := p.trans eq
  have z := congrArg Prod.snd r
  simp only [level_at,Prod.snd_add,add_left_inj] at z
  obtain rfl := parallel_rows y z
  rw [linear_at (path_linear s k) i,linear_at (path_linear s k) o,add_assoc,add_assoc] at r
  have f : (i:ℤ)+0 = (o:ℤ)+x := congrArg Prod.fst (add_left_cancel r)
  rcases Line.abroad_one v with rfl|rfl
  · rw [show o=i by omega] at v
    have q := Line.pair_iff.mpr (.inl a)
    rw [Line.used,Bool.and_eq_true,Line.deniedAt,Bool.and_eq_true,decide_eq_true_eq] at q
    exact v.1 q.1.2
  rw [show o=i+1 by omega] at v
  simp [Line.abroad,d] at v

end Swap
end
end HP3D.Lower.Patch
