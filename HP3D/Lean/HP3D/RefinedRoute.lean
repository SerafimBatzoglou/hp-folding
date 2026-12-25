module

public import HP3D.RefinedBook

/-! Verified replay for a path of exact masks. The remaining overlap after a row is computed by truncated subtraction. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Refined
open Six

def wage (A : ℕ) : List ℕ → ℤ
  | [] => 0
  | i::l => (page A i).gain + wage A l

def route (A N e k : ℕ) : ℕ → ℕ → Flags → List ℕ → Bool
  | r, _, f, [] => decide (r=e ∧ f.length=k)
  | r, w, f, i::l =>
    let s := page A i
    decide (i<N ∧ Accept r s.x s.i ∧ s.n<f.length) &&
      matchesRow s w (f.take s.n) &&
      route A N e k s.next (w-(s.n+1)) (f.drop (s.n+1)) l

variable {A N e k r w : ℕ} {f u : Flags} {l : List ℕ}

theorem route_size (h : route A N e k r w f l) : k ≤ f.length := by
  induction l generalizing r w f with
  | nil =>
    simp only [route,decide_eq_true_eq] at h
    omega
  | cons i l ih =>
    have t := ih (Bool.and_eq_true_iff.mp h).2
    rw [List.length_drop] at t
    omega

theorem run (v : Valid A 0 N) (h : route A N e k r w f l)
    (b : Agree w u f) {t : Flags} {z : ℤ}
    (p : Carry e (u.drop (u.length-k) ++ t) z) : Carry r (u++t) (wage A l+z) := by
  induction l generalizing r w u f with
  | nil =>
    simp only [route,decide_eq_true_eq] at h
    rw [wage,zero_add,h.1]
    rw [b.1,h.2,Nat.sub_self,List.drop_zero] at p
    exact p
  | cons i l ih =>
    simp only [route,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨d,a,n⟩,y⟩,q⟩ := h
    let s := page A i
    have len := b.1
    have g : s.n<u.length := len.symm ▸ n
    have w := route_size q
    rw [List.length_drop] at w
    have tail : Carry e ((u.drop (s.n+1)).drop ((u.drop (s.n+1)).length-k) ++ t) z := by
      rw [List.drop_drop,List.length_drop,show s.n+1+(u.length-(s.n+1)-k)=u.length-k by
        unfold s; omega]
      exact p
    have m := ih q (b.drop _) tail
    have ck : ok s := v i (Nat.zero_le _) (by omega)
    have x := access ck y (List.length_take_of_le n.le) (b.take _)
    have l0 : (u.take s.n).length=s.n := by simp [g.le]
    have g0 := s.prepend (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ck).1).1 a l0 x u[s.n] m
    rw [wage,add_assoc]
    rw [← List.cons_append,← List.drop_eq_getElem_cons g,← List.append_assoc,
      List.take_append_drop] at g0
    exact g0

end Detour.Library.Refined

end HP3D.Profile.Runs.Strip
