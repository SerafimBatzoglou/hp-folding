module

public import SquareHP.BundleEnds

/-! A section on the original rank clocks with all required vertical
    or horizontal H adjacencies, including both endpoint columns.
    Exceptional ranks are per word, not per drawing fragment. -/
@[expose] public section
namespace SquareHP.Draw

def Rack (x : Ports) := ∀ r, r < 4 → Adj (x r) (x (r+1))

def Spelled (c : Times) (E : Finset ℕ) (a b : ℕ) (x y : Ports) (S : Regions) :=
  a ≤ b ∧ ∃ v, Ribbon c v a b S ∧
    (∀ r, r ≤ 4 → v r a = x r ∧ v r b = y r) ∧
    ∀ k, a ≤ k → k ≤ b → k ∉ E → ∀ r, r < 4 → Adj (v r k) (v (r+1) k)

theorem Reads.retable {v w : ℕ → Site} {t a b S}
    (u : Reads t v a b S) (eq : ∀ k, a ≤ k → k ≤ b → v k = w k) : Reads t w a b S := by
  obtain ⟨f,e,q,r,p⟩ := u
  exact ⟨f,fun k l h => (e k l h).trans (eq k l h),q,r,p⟩

variable {c : Times} {E : Finset ℕ} {a b d : ℕ} {x y z : Ports} {S T : Regions}

theorem Spelled.join (l : Spelled c E a b x y S) (h : Spelled c E b d y z T)
    (time : ∀ r, r ≤ 4 → Monotone (c r)) (m : Touch S T y) :
    Spelled c E a d x z (mergeSites S T) := by
  obtain ⟨u,v,p,e,f⟩ := l
  obtain ⟨w,t,q,g,k⟩ := h
  let V : Positions := fun r i => if i ≤ b then v r i else t r i
  have left (r i) (hi : i ≤ b) : V r i = v r i := ite_eq_left hi
  have right (r i) (hr : r ≤ 4) (lo : b ≤ i) : V r i = t r i := by
    rcases lo.eq_or_lt with rfl|lt
    · exact ((left r b le_rfl).trans (e r hr).2).trans (g r hr).1.symm
    exact ite_eq_right (by omega)
  refine ⟨u.trans w,V,⟨?_,?_⟩,?_,?_⟩
  · intro r i
    have A : Reads (c r) (V r) a b (S r) :=
      (p.lane r i).retable (fun j _ s => (left r j s).symm)
    have B : Reads (c r) (V r) b d (T r) :=
      (q.lane r i).retable (fun j s _ => (right r j i s).symm)
    apply A.join B u w (time r i) _ (fun _ => Or.inl) (fun _ => Or.inr)
    intro j s t
    exact (m r i r i j s t).2.trans (((left r b le_rfl).trans (e r i).2).symm)
  · intro r i s j z l h
    rcases l with l|l <;> rcases h with h|h
    · exact p.exclusive r i s j z l h
    · exact (m r i s j z l h).1
    · exact (m s j r i z h l).1.symm
    exact q.exclusive r i s j z l h
  · intro r i
    exact ⟨(left r a u).trans (e r i).1,(right r d i w).trans (g r i).2⟩
  intro i l h safe r j
  rcases le_total i b with lt|gt
  · rw [left _ _ lt,left _ _ lt]
    exact f i l lt safe r j
  rw [right _ _ j.le gt,right _ _ j gt]
  exact k i gt h safe r j

theorem Bundle.spell {n : Costs} (u : Bundle x y n S) (a : ℕ)
    (time : ∀ r, r ≤ 4 → c r (a+1) = c r a+n r) (p : Rack x) (q : Rack y) :
    Spelled c E a (a+1) x y S := by
  let v : Positions := fun r k => if k = a then x r else y r
  have l (r) : v r a = x r := ite_eq_left rfl
  have h (r) : v r (a+1) = y r := ite_eq_right (by omega)
  refine ⟨by omega,v,⟨?_,u.exclusive⟩,fun r _ => ⟨l r,h r⟩,?_⟩
  · intro r i
    apply Reads.single _ (time r i)
    rw [l,h]
    exact u.lane r i
  intro k b d _ r i
  rcases (show k = a ∨ k = a+1 by omega) with rfl|rfl
  · rw [l,l]; exact p r i
  rw [h,h]; exact q r i

end SquareHP.Draw
