module

public import HP3D.StripSixStep

/-! Pack the instruction dictionary into 46-bit digits. Index range and all referenced instructions are verified separately from the numerical stop tests. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Six

def page (A i : ℕ) := Step.decode (A >>> (46*i))

def checked (A N : ℕ) : Bool := (List.range N).all fun j => (page A j).check

theorem page_ok {A N i : ℕ} (h : checked A N) (k : i<N) : (page A i).check :=
  List.all_eq_true.mp h i (List.mem_range.mpr k)

def wage (A : ℕ) : List ℕ → ℤ
  | [] => 0
  | i::l => (page A i).gain + wage A l

def route (A N e k : ℕ) : ℕ → Flags → List ℕ → Bool
  | r, f, [] => decide (r=e ∧ f.length=k)
  | r, f, i::l =>
    let s := page A i
    decide (i<N ∧ Accept r s.x s.i ∧ s.n<f.length) &&
      fits s.mask (f.take s.n) &&
      route A N e k s.next (f.drop (s.n+1)) l

variable {A N e k r : ℕ} {f u : Flags} {l : List ℕ}

theorem route_size (h : route A N e k r f l) : k ≤ f.length := by
  induction l generalizing r f with
  | nil =>
    simp only [route,decide_eq_true_eq] at h
    omega
  | cons i l ih =>
    have t := ih (Bool.and_eq_true_iff.mp h).2
    rw [List.length_drop] at t
    omega

theorem run (v : checked A N) (h : route A N e k r f l)
    (b : below u f) {t : Flags} {z : ℤ}
    (p : Carry e (u.drop (u.length-k) ++ t) z) : Carry r (u++t) (wage A l+z) := by
  induction l generalizing r u f with
  | nil =>
    simp only [route,decide_eq_true_eq] at h
    rw [wage,zero_add,h.1]
    rw [below_length b,h.2,Nat.sub_self,List.drop_zero] at p
    exact p
  | cons i l ih =>
    simp only [route,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨d,a,n⟩,y⟩,q⟩ := h
    let s := page A i
    have len := below_length b
    have g : s.n<u.length := len.symm ▸ n
    have w := route_size q
    rw [List.length_drop] at w
    have tail : Carry e ((u.drop (s.n+1)).drop ((u.drop (s.n+1)).length-k) ++ t) z := by
      rw [List.drop_drop,List.length_drop,show s.n+1+(u.length-(s.n+1)-k)=u.length-k by
        unfold s; omega]
      exact p
    have m := ih q (below_parts b _).2 tail
    have x := fits_down y (below_parts b _).1
    have l0 : (u.take s.n).length=s.n := by simp [g.le]
    have g0 := s.extend (page_ok v d) a l0 x u[s.n] m
    rw [wage,add_assoc]
    rw [← List.cons_append,← List.drop_eq_getElem_cons g,← List.append_assoc,
      List.take_append_drop] at g0
    exact g0

end Detour.Library.Six

end HP3D.Profile.Runs.Strip
