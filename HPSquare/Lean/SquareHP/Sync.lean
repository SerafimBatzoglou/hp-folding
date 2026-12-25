module

public import SquareHP.Bills

/-! The strict perimeter test at the four inner spacers forces both
    boundary numbers and then forces both block identities. -/
@[expose] public section
namespace SquareHP.Rails
open Size

theorem Size.equal_numbers (s : Size) {i j k : ℕ}
    (ineq : ∀ u, u ≤ 3 →
      4*s.V i u < 4 + 3*s.V j u + s.V k u + 2*s.ordinaryMass) : i = j ∧ i = k := by
  have fit (u) (p : u ≤ 3) : Code.Fits (s.scaleW/4) s.ordinaryMass
      (signedCode i u) (signedCode j u) (signedCode k u) := ineq u p
  have a := fit 0 (by decide)
  have b := fit 1 (by decide)
  have c := fit 2 (by decide)
  have d := fit 3 le_rfl
  have e := Code.synchronize (i := (i:ℤ)+1) (o := (j:ℤ)+1) (c := (k:ℤ)+1) s.mass_pos a b c d
  omega

namespace Window
variable {s : Size} {l n : ℕ} {G : Grid (s.width l) n} (W : Window G s.baseLink (s.pitch l))
  {o c : Fin 5} {outer center : ℕ → ℕ} {j u : ℕ}

theorem forced (hj : j ≤ s.countF l) (p : u ≤ 3)
    (ro : s.BoundaryRule l true outer) (rc : s.BoundaryRule l false center)
    (x : ¬W.bad true o u) (y : ¬W.bad false c u)
    (need : 4*s.V j u < 4 + ((G o).mass outer (W.idx u) : ℤ) + (G c).mass center (W.idx u)) :
    W.numbered (s.countF l) o u ∧ W.numbered (s.countF l) c u := by
  let M := (251*s.scaleW)/1000
  have bound (i) (b : i ≤ s.countF l) (v : ℕ) : s.V i v ≤ M := by
    have := (s.V_bounds b v).2.1
    unfold M
    omega
  have pos : 0 ≤ M := by
    have := bound j hj u
    have := (s.V_bounds hj u).2.2
    omega
  have z := Code.both (W := M) (s.V_bounds hj u).1 (by unfold M; omega) s.scale_margin need
  constructor
  · by_contra no
    have a := W.bill ro p x (M := 0) le_rfl
      (fun i b v t h => False.elim (no ⟨i,b,v,t,h⟩))
    have b := W.bill rc p y pos (fun i b v _ _ => bound i b v)
    simp only [tollWidth,Bool.false_eq_true,↓reduceIte] at a b
    omega
  · by_contra no
    have a := W.bill ro p x pos (fun i b v _ _ => bound i b v)
    have b := W.bill rc p y (M := 0) le_rfl
      (fun i b v t h => False.elim (no ⟨i,b,v,t,h⟩))
    simp only [tollWidth,Bool.false_eq_true,↓reduceIte] at a b
    omega

theorem sync (hj : j ≤ s.countF l)
    (ro : s.BoundaryRule l true outer) (rc : s.BoundaryRule l false center)
    (need : ∀ u, u ≤ 3 →
      4*s.V j u < 4 + ((G o).mass outer (W.idx u) : ℤ) + (G c).mass center (W.idx u)) :
    ∀ u, u ≤ 3 → W.atSlot o u (number j u) ∧ W.atSlot c u (number j u) := by
  obtain ⟨a,pa,x,y⟩ := W.clear o c
  obtain ⟨⟨_,_,_,b,e⟩,⟨_,_,_,d,g⟩⟩ := W.forced hj pa ro rc x y (need a pa)
  have cleanO {v} (p : v ≤ 3) := W.clean pa b e true p
  have cleanC {v} (p : v ≤ 3) := W.clean pa d g false p
  have all (u) (p : u ≤ 3) := W.forced hj p ro rc (cleanO p) (cleanC p) (need u p)
  obtain ⟨i,hi,O⟩ := W.align (r := o) (fun u p => (all u p).1)
  obtain ⟨k,hk,C⟩ := W.align (r := c) (fun u p => (all u p).2)
  have eq : j = i ∧ j = k := by
    apply s.equal_numbers
    intro u p
    have ao := W.exact_bill ro p (cleanO p) hi (O u p)
    have ac := W.exact_bill rc p (cleanC p) hk (C u p)
    have := need u p
    simp only [tollWidth,Bool.false_eq_true,↓reduceIte] at ao ac
    omega
  intro u p
  exact ⟨eq.1.symm ▸ O u p,eq.2.symm ▸ C u p⟩

end Window
end SquareHP.Rails
