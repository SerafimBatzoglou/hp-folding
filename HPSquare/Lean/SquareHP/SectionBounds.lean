module

public import SquareHP.Confinement

/-! Each nonzero face index lies between two rim sites on its chart
    vertical. This works also with multiple crossings and reversed signs. -/
@[expose] public section
namespace SquareHP
open Wall

namespace Scan

theorem two_changes (g : ℤ → ℤ) {a b t : ℤ} (bound : ∀ i, g i ≠ 0 → a ≤ i ∧ i < b)
    (m : g t ≠ 0) : ∃ u v, u ≤ t ∧ t < v ∧ g (u-1) ≠ g u ∧ g (v-1) ≠ g v := by
  have h := bound t m
  have w : ∃ u, u ≤ t ∧ g (u-1) ≠ g u := by
    by_contra! k
    have r := propagate g (show a-1 ≤ t by omega) (fun i _ c => k i c)
    have := bound (a-1) (r ▸ m : g (a-1) ≠ 0)
    omega
  have z : ∃ v, t < v ∧ g (v-1) ≠ g v := by
    by_contra! k
    have r := propagate g h.2.le (fun i c _ => k i c)
    have := bound b (r ▸ m : g b ≠ 0)
    omega
  obtain ⟨u,c,d⟩ := w
  obtain ⟨v,e,f⟩ := z
  exact ⟨u,v,c,e,d,f⟩

end Scan

theorem Wall.Envelope.between {S Z d l : ℤ} {p q x : Site}
    (h : Envelope S Z d l p) (g : Envelope S Z d l q)
    (a : x.1 = p.1) (b : x.1 = q.1)
    (c : (p.2 ≤ x.2 ∧ x.2 ≤ q.2) ∨ (q.2 ≤ x.2 ∧ x.2 ≤ p.2)) :
    Envelope S Z d l x := by
  constructor
  · have := h.rough
    have := g.rough
    omega
  · intro u v
    have := h.central (by omega) (by omega)
    have := g.central (by omega) (by omega)
    omega

namespace Rails.Size.Program.Cell
open Flux Scan
variable {s : Size} {B : s.Program} {f : Fold B.schedule.tape.word} (C : B.Cell f)

theorem slice_rim {b : Bool} {i t : ℤ} (m : point b i t ∈ C.region) :
    ∃ u v, u ≤ t ∧ t < v ∧ point b i u ∈ C.rim ∧ point b i v ∈ C.rim := by
  obtain ⟨D,incl,_⟩ := C.walk.closed
  let g := fun t => C.value (point b i t)
  have bound (k) (n : g k ≠ 0) : lo D (!b) ≤ k ∧ k < hi D (!b) := by
    have e := face_box C.vanishes C.support incl (x := point b i k) n
    cases b
    · exact e.2.2
    · exact ⟨e.1,e.2.1⟩
  have rim (k) (n : g (k-1) ≠ g k) : point b i k ∈ C.rim := by
    unfold g at n
    cases b
    · exact C.jump_on_rim (i := i) (u := k) n
    · have a : Adj (k,i) (k,i+1) := by simp [Adj,dirs,Prod.mk_sub_mk]
      have j : jump C.value (k,i) (k,i+1) ≠ 0 := by
        simpa [jump,left,west,sub_eq_zero] using (show C.value (k-1,i) ≠ C.value (k,i) from n)
      exact (C.support _ _ a j).1
  obtain ⟨u,v,a,c,d,e⟩ := two_changes g bound (t := t) m
  exact ⟨u,v,a,c,rim u d,rim v e⟩

theorem interior_bounds {S Z d l : ℤ} (A : Chart)
    (h : ∀ p ∈ C.rim, Wall.Envelope S Z d l (A.map p)) {x : Site} (m : x ∈ C.region) :
    Wall.Envelope S Z d l (A.map x) := by
  have n : point A.swap (proj A.swap x) (proj (!A.swap) x) ∈ C.region := by
    cases A.swap <;> exact m
  obtain ⟨u,v,a,b,c,e⟩ := C.slice_rim n
  apply (h _ c).between (h _ e)
  all_goals
    cases g : A.swap <;> simp only [Chart.map,g,point,proj,inward,Bool.not_true,
      Bool.not_false,Bool.false_eq_true,↓reduceIte] at a b ⊢ <;>
      split_ifs <;> omega

end Rails.Size.Program.Cell

namespace Rails.Size.Plan
variable {P : Plan} {f : Fold P.word} {low : 672*(P.size.ceiling-f.score) < P.size.mobile}
  {x y : P.program.Entry f} {U : P.program.Brackets f x y}
  {A : Chart} {r : Bool} {l : ℤ}

theorem Confinement.inside (C : P.Confinement f low U A r l)
    {p : Site} (m : p ∈ (U.trap low).region) : Envelope P.S P.Z P.wallMargin l (A.map p) :=
  (U.trap low).interior_bounds A C.rim m

end Rails.Size.Plan
end SquareHP
