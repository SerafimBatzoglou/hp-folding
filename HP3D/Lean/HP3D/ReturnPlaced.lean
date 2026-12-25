module

public import HP3D.ReturnMiddle

/-! Concatenate the approaches and the connector without losing the two prescribed visits. The complete normalized route has at most 23 straight segments. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Face
open Grid Lower FccHP

theorem stitch {A B C : Set Cell} {x y a b : Cell} {r s t l m n : ℕ}
    (p : Wire A x a r l) (q : Wire B a b s m) (u : Wire C b y t n)
    (i : ∀ d ∈ A, d ∈ B → d = a) (j : ∀ d ∈ A ∪ B, d ∈ C → d = b) :
    ∃ v, Trace (A ∪ B ∪ C) x y (r+s+t) v ∧ Simple v (r+s+t) ∧
      Short (l+m+n) (steps v (r+s+t)) ∧ v r = a ∧ v (r+s) = b := by
  obtain ⟨v,d,e,f⟩ := p
  obtain ⟨w,g,h,z⟩ := q
  obtain ⟨o,c,k,y⟩ := u
  have a₁ := d.append g
  refine ⟨_,a₁.append c,(e.append d g h i).append a₁ c k j,?_,?_,?_⟩
  · rw [steps_paste (a₁.finish.trans c.start.symm),steps_paste (d.finish.trans g.start.symm)]
    exact (f.append z).append y
  · rw [paste_left _ _ _ (by omega : r ≤ r+s),paste_left _ _ _ le_rfl,d.finish]
  rw [paste_left _ _ _ le_rfl,a₁.finish]

def room (p q : ℤ) (f : Bool) := flank 0 p f ∪ middle f ∪ flank 1 q f

def Visits (p q : ℤ) (f : Bool) (n i j : ℕ) :=
  ∃ v, Trace (room p q f) (pt 0 p 0) (pt 1 q 0) n v ∧ Simple v n ∧
    Short 23 (steps v n) ∧ v i = head 0 f ∧ v j = head 1 f

theorem visits {p q : ℤ} (a : 0 ≤ p ∧ p ≤ 2) (b : 0 ≤ q ∧ q ≤ 2)
    (f : Bool) (n i j : ℕ) (l : rise f - p < i) (d : i < j) (u : (j:ℤ)+rise f-q < n) :
    Visits p q f n i j := by
  have z : 2 ≤ rise f := by cases f <;> decide
  have v := stitch (arm 0 p f a i l) (crossing f (j-i) (by omega))
    (flip (arm 1 q f b (n-j) (by omega))) (fun _ => common) (by
      rintro w (k|k) e
      · have := (flank_pos k).1
        have := (flank_pos e).1
        omega
      exact common e k)
  rw [show i+(j-i)=j by omega,show j+(n-j)=n by omega] at v
  exact v

def selectedSites (f : Bool) : Finset Site := {site (head 0 f), site (head 1 f)}

theorem Visits.placed {p q : ℤ} {f : Bool} {a : Gaps} {i j : ℕ}
    (v : Visits p q f (Lower.span a) i j)
    (l : (core a)[i]? = some .H) (r : (core a)[j]? = some .H) :
    Lower.Placed a (room p q f) (pt 0 p 0) (pt 1 q 0) 23 (selectedSites f) := by
  obtain ⟨w,d,e,g,h,k⟩ := v
  have x : i < (core a).length := List.getElem?_eq_some_iff.mp l |>.choose
  have y : j < (core a).length := List.getElem?_eq_some_iff.mp r |>.choose
  rw [core_length] at x y
  refine ⟨w,d,e,g,?_⟩
  intro z hz
  simp only [selectedSites,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact ⟨i,by omega,l,congrArg site h⟩
  exact ⟨j,by omega,r,congrArg site k⟩

end Face

end HP3D.Profile.Runs.Returns
