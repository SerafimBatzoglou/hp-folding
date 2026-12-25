module

public import SquareHP.Model

/-! A self-avoiding lattice path in a horizontal slab. The top level
    contains just the endpoint. A local constraint is checked on the
    half-open slab so adjacent slabs can be concatenated directly. -/
@[expose] public section
namespace SquareHP.Draw

def Climb (x y z : ℤ) (h n : ℕ) (S : Site → Prop) : Prop :=
  ∃ f : ℕ → Site, f 0 = (x,y) ∧ f n = (z,y+h) ∧
    (∀ i, i < n → Adj (f i) (f (i+1))) ∧
    (∀ i j, i < j → j ≤ n → f i ≠ f j) ∧
    ∀ i, i < n → y ≤ (f i).2 ∧ (f i).2 < y+h ∧ S (f i)

namespace Climb
variable {x y z w : ℤ} {h n k m : ℕ} {S T : Site → Prop}

theorem relax (a : Climb x y z h n S) (b : ∀ p, y ≤ p.2 → p.2 < y+h → S p → T p) :
    Climb x y z h n T := by
  obtain ⟨f,u,v,e,d,r⟩ := a
  refine ⟨f,u,v,e,d,fun i hi => ?_⟩
  obtain ⟨lo,up,c⟩ := r i hi
  exact ⟨lo,up,b _ lo up c⟩

theorem join (a : Climb x y z h n S) (b : Climb z (y+h) w k m S) :
    Climb x y w (h+k) (n+m) S := by
  obtain ⟨f,u,v,e,d,r⟩ := a
  obtain ⟨g,t,l,q,s,p⟩ := b
  let F := fun i => if i < n then f i else g (i-n)
  have left (i : ℕ) (hi : i ≤ n) : F i = f i := by
    rcases hi.eq_or_lt with rfl | b
    · simp [F,t,v]
    exact ite_eq_left b
  have right (i : ℕ) (hi : n ≤ i) : F i = g (i-n) := ite_eq_right (by omega)
  refine ⟨F,(left _ (by omega)).trans u,?_,?_,?_,?_⟩
  · rw [right _ (by omega),Nat.add_sub_cancel_left,l,Nat.cast_add,add_assoc]
  · intro i hi
    by_cases b : i < n
    · rw [left i b.le,left _ b]
      exact e _ b
    rw [right i (by omega),right _ (by omega),show i+1-n = i-n+1 by omega]
    exact q _ (by omega)
  · intro i j lt hj
    by_cases a : j ≤ n
    · rw [left _ (by omega),left j a]
      exact d i j lt a
    rw [right j (by omega)]
    by_cases b : n ≤ i
    · rw [right i b]
      exact s _ _ (by omega) (by omega)
    rw [left i (by omega)]
    have l₁ := (r i (by omega)).2.1
    have l₂ : y+h ≤ (g (j-n)).2 := by
      rcases (show j-n ≤ m by omega).eq_or_lt with h|h
      · rw [h,l]; dsimp; omega
      exact (p _ h).1
    intro eq
    rw [eq] at l₁
    omega
  intro i hi
  by_cases b : i < n
  · rw [left i b.le]
    obtain ⟨a,c,t⟩ := r _ b
    exact ⟨a,by omega,t⟩
  rw [right i (by omega)]
  obtain ⟨a,c,t⟩ := p (i-n) (by omega)
  exact ⟨by omega,by omega,t⟩

theorem rise (x y : ℤ) (h : ℕ) (ok : ∀ j, y ≤ j → j < y+h → S (x,j)) :
    Climb x y x h h S := by
  refine ⟨fun i => (x,y+i),by simp,rfl,?_,?_,?_⟩
  · intro i _
    simpa [Prod.mk_add_mk,add_assoc] using adj_add (by decide : (0,1) ∈ dirs) (x,y+(i:ℤ))
  · intro i j lt _ eq
    have := congrArg Prod.snd eq
    dsimp at this
    omega
  intro i hi
  dsimp
  exact ⟨by omega,by omega,ok _ (by omega) (by omega)⟩

end Climb
end SquareHP.Draw
