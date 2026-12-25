module

public import HP3D.SixSeam

/-! Read the positive face backward to the split. Cross the intervening polar run and then read the negative face forward. The endpoint heights bracket every visited site. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts
noncomputable section
namespace Pads

variable {n w : ℕ} {f : Bool} {a b : Gaps} {j k u v : ℕ} {A B : Finset Site}

def Half (n : ℕ) (f : Bool) (a : Gaps) (k : ℕ) (A : Finset Site) (u : ℕ) :=
  ∃ (h : ℤ) (z : Cell), (if f then h ≤ 0 else (n:ℤ) ≤ -h) ∧
    z 2 = Prism.sign f h ∧ Built a (zone n f h) (root f) z k A A u

theorem make_half {s : Set Cell} {z : Cell}
    (p : Built a s (entry w f).start z k A A u)
    (y : if f then z 2 ≤ 0 else (n:ℤ) ≤ -(z 2))
    (h : ∀ r ∈ s, safe w f r ∧ z 2 ≤ r 2 ∧ (if f then r 2 < n else r 2 ≤ 0)) :
    Half n f a k ((Prism.place w f).carry A) u := by
  have d := p.transform (Prism.place w f) (t:=zone n f (z 2)) (by
    intro r e
    obtain ⟨l,m,c⟩ := h r e
    exact in_zone l m c)
  rw [begin_at] at d
  refine ⟨_,_,y,?_,d⟩
  cases f <;> simp [Prism.place,Prism.sign,Frame.pos]

theorem meet (p : Half n true a j A u) (q : Half n false b k B v) (m : ℕ) :
    ∃ s x y D, Lower.Placed (a.reverse++[m]++b) s x y (j+3+k) D ∧
      (∀ d ∈ s, x 2 ≤ d 2 ∧ d 2 ≤ y 2) ∧
      volume (B∪A) + 2*(u+v) ≤ volume D := by
  obtain ⟨g,x,l,e,r⟩ := p
  obtain ⟨h,y,t,d,i⟩ := q
  have z := r.reverse.join (polar m A) (fun _ a b => a.2.2 b)
  have c := z.append i (by
    rintro w (a|a) b
    · have j : 1 ≤ w 1 := a.1
      have k : w 1 ≤ 0 := b.1
      omega
    exact b.2.2 a)
  rw [union_empty,Nat.add_zero] at c
  obtain ⟨D,o,w⟩ := c.settle (Finset.Subset.refl _)
  refine ⟨_,_,_,_,o,?_,by rwa [union_comm]⟩
  rintro p ((a|a)|a) <;> simp only [zone,Set.mem_ofPred_eq,seam,Prism.sign,Bool.false_eq_true,
    ite_true,ite_false] at a l e t d <;> omega

end Pads
end

end Tiles

end HP3D.Profile.Runs
