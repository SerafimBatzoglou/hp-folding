module

public import HP3D.StripTurn

/-! Convert the two independent side certificates into a valid fold counted by the original short-bridge optimizer. The last gap remains part of the input. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

variable {a b w p q t : Gaps} {n m k l r N j : ℕ} {A B : Finset Site}

theorem score (h : Face a (lo n) n k A) (g : Face b 0 m l B)
    (eq : t = p++(a++w++b)++q++[j])
    (e : 5 ≤ w.length) (u : 66 ≤ p.length) (v : 66 ≤ q.length)
    (i : n ≤ m+r) (o : m ≤ n+r) (y : k+l+13 ≤ budget N t) :
    mass (lo n) n A + mass 0 m B + 2*positives t ≤
      2*HP3D.value N t + 2*t.length + 226 + 50*r := by
  obtain ⟨x,z,d,f,c⟩ := extend h g e u v
  subst t
  have a' := Sweep.bridge_score (n:=N) (r:=j) (Turn.turn c)
    (by
      rintro _ ⟨p,s,rfl⟩
      exact extrema d f p s) (by omega)
  rw [Turn.count] at a'
  have := balance i o h.extra g.extra
  omega

end

end HP3D.Profile.Runs.Strip
