module

public import HP3D.StripSupply

/-! One uniform estimate for all input lengths. A certified list can cover an arbitrary contiguous interval of the actual gaps. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
namespace Ticket

variable {x y t : Gaps} {l : Book} {N D : ℕ}

theorem Supply.value (h : Supply D l) (e : t=x++read l++y) (size : D ≤ N) :
    income l + 2*positives t ≤ 2*HP3D.value N t + 2*t.length + 2226 + 212*D := by
  by_cases s : 213 ≤ l.length
  · obtain ⟨p,a,w,b,q,rfl,hp,hq,hw,ia,ib,ma,mb⟩ := select l s
    obtain ⟨u,f,k,A,i,ga,ka,ta⟩ := h.sectionCost p a (w++b++q)
      (by simp [List.append_assoc]) ia (lo (levels a))
    obtain ⟨v,g,j,B,o,gb,jb,tb⟩ := h.sectionCost (p++a++w) b q
      (by simp [List.append_assoc]) ib 0
    obtain ⟨s,c,d,r,eq,cv,sv,dv⟩ := trim e hp hq hw i o
    have cost := budget_bound e hp size
    have m := score (N:=N) ga gb eq cv sv dv ma mb (by omega)
    have := loss h.bounded hp hq hw
    omega
  have u := (limit h.bounded).trans
    (Nat.mul_le_mul_left D (show l.length ≤ 212 by omega))
  have := pos_le t
  omega

def Offered (D : ℕ) (t : Gaps) (v : ℕ) :=
  ∃ l : Book, Supply D l ∧ v ≤ income l ∧ ∃ x y, t=x++read l++y

theorem Offered.bound {v : ℕ} (h : Offered D t v) (size : D ≤ N) :
    v + 2*positives t ≤ 2*HP3D.value N t + 2*t.length + 2226 + 212*D := by
  obtain ⟨l,s,o,x,y,r⟩ := h
  have := s.value r size
  omega

end Ticket
end

end HP3D.Profile.Runs.Strip
