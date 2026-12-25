module

public import HP3D.StripRequests

/-! Turn a tree with reusable subproofs and four known flags into a funded nonempty cut. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Train

abbrev Offers := Flags → Credit → Prop

def LocalCharge (F c : Flags → ℤ) :=
  ∀ (x : Bool) (w : Flags) (y : Bool) (f : Flags), w.length=3 →
    F (x::(w++y::f)) = c (x::(w++[y])) + F (w++y::f)

/-- Every nonterminal node pays for advancing one position on both
possible next flags. A stop supplies an entire menu for the new cut. -/
inductive Covers (M Z : ℕ) (c : Flags → ℤ) (A : Offers) :
    ℕ → Bool → Flags → Request → Prop where
  | stop {k w b R} (h : A w b) (e : ∀ i r, b i r → R [] i r) :
      Covers M Z c A k true w R
  | fork {k past x w R} (G : Bool → Request)
      (e : ∀ y, Progresses M Z R (G y) x (c (x::(w++[y]))) past)
      (h : ∀ y, Covers M Z c A k true (w++[y]) (G y)) :
      Covers M Z c A (k+1) past (x::w) R

variable {M Z k : ℕ} {A : Offers} {F c : Flags → ℤ} {a : Credit}
    {R : Request} {past : Bool} {w : Flags}

theorem Covers.run (h : Covers M Z c A k past w R) (p : LocalCharge F c)
    {u f : Flags} {z : ℤ} (l : w.length = 4) (t : k ≤ f.length)
    (v : u.length + k ≤ Z) (r : past = true → u ≠ []) (e : AtCut M Z a u z R) :
    ∃ b m s, u++(w++f)=m++s ∧ m ≠ [] ∧ 4 ≤ s.length ∧
      A (s.take 4) b ∧ Fund M Z a b m (z + F (w++f) - F s) := by
  induction h generalizing u f z with
  | @stop k w b R h g =>
    have t : (w++f).take 4 = w := by rw [← l,List.take_left]
    refine ⟨b,u,w++f,rfl,r rfl,by simp [l],t.symm ▸ h,?_⟩
    rw [add_sub_cancel_right]
    exact e.fund (r rfl) g
  | @fork k past x w R G g h ih =>
    obtain _|⟨y,f⟩ := f
    · simp at t
    have l' : w.length=3 := by simp at l; omega
    have v' := e.step (g y) (by omega) r
    obtain ⟨b,m,s,q,i,j,o,d⟩ := ih y (u:=u++[x]) (f:=f)
      (by simp [l']) (by simpa using t)
      (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
      (by simp) v'
    simp only [List.append_assoc,List.cons_append,List.nil_append] at q d
    refine ⟨b,m,s,q,i,j,o,?_⟩
    rw [List.cons_append,p x w y f l',← add_assoc]
    exact d

end Train

end Detour.Library
end HP3D.Profile.Runs.Strip
