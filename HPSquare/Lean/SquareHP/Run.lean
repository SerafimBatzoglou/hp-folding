module

public import SquareHP.Flux

/-! A nonempty list of sites represented by a time function on the
    valid range. Count vertices, so disjoint neighboring pieces add. -/
@[expose] public section
namespace SquareHP.Draw

def Run (a b : Site) (n : ℕ) (S : Site → Prop) : Prop :=
  0 < n ∧ ∃ f : ℕ → Site, f 0 = a ∧ f (n-1) = b ∧
    (∀ i, i+1 < n → Adj (f i) (f (i+1))) ∧
    (∀ i j, i < j → j < n → f i ≠ f j) ∧ ∀ i, i < n → S (f i)

namespace Run
variable {a b c d : Site} {n m : ℕ} {S T U : Site → Prop}

theorem weaken (r : Run a b n S) (h : ∀ p, S p → T p) : Run a b n T := by
  obtain ⟨w,f,e,l,g,j,u⟩ := r
  exact ⟨w,f,e,l,g,j,fun i hi => h _ (u i hi)⟩

theorem reverse (r : Run a b n S) : Run b a n S := by
  obtain ⟨w,f,e,l,g,j,u⟩ := r
  refine ⟨w,fun i => f (n-1-i),l,by simpa using e,?_,?_,fun i _ => u _ (by omega)⟩
  · intro i hi
    apply adj_symm
    dsimp only
    rw [show n-1-i = n-1-(i+1)+1 by omega]
    exact g _ (by omega)
  intro i k lt hk eq
  exact j (n-1-k) (n-1-i) (by omega) (by omega) eq.symm

theorem transform (r : Run a b n S) (g : Site → Site) (inj : Function.Injective g)
    (step : ∀ x y, Adj x y → Adj (g x) (g y)) (into : ∀ x, S x → T (g x)) :
    Run (g a) (g b) n T := by
  obtain ⟨w,f,e,l,h,j,u⟩ := r
  exact ⟨w,fun i => g (f i),congrArg g e,congrArg g l,fun i hi => step _ _ (h i hi),
    fun i k lt hk eq => j i k lt hk (inj eq),fun i hi => into _ (u i hi)⟩

theorem splice (r : Run a b n S) (t : Run c d m T) (e : Adj b c)
    (sep : ∀ p, S p → T p → False) (s : ∀ p, S p → U p) (u : ∀ p, T p → U p) :
    Run a d (n+m) U := by
  obtain ⟨w,f,l,z,g,j,v⟩ := r
  obtain ⟨p,h,i,k,q,y,o⟩ := t
  let H := fun x => if x < n then f x else h (x-n)
  have L (x) (hx : x < n) : H x = f x := ite_eq_left hx
  have R (x) (hx : n ≤ x) : H x = h (x-n) := ite_eq_right (by omega)
  refine ⟨by omega,H,(L _ w).trans l,?_,?_,?_,?_⟩
  · rw [R _ (by omega),show n+m-1-n = m-1 by omega,k]
  · intro x hx
    by_cases a : x+1 < n
    · rw [L x (by omega),L _ a]
      exact g _ a
    rw [R (x+1) (by omega)]
    by_cases b : x < n
    · rw [L _ b,show x+1-n = 0 by omega,show x = n-1 by omega,i,z]
      exact e
    rw [R _ (by omega),show x+1-n = x-n+1 by omega]
    exact q _ (by omega)
  · intro x k lt hk
    by_cases a : k < n
    · rw [L _ (by omega),L _ a]
      exact j x k lt a
    rw [R k (by omega)]
    by_cases b : x < n
    · rw [L x b]
      intro eq
      exact sep _ (eq ▸ v x b) (o (k-n) (by omega))
    rw [R x (by omega)]
    exact y _ _ (by omega) (by omega)
  intro x hx
  by_cases a : x < n
  · rw [L _ a]
    exact s _ (v _ a)
  rw [R _ (by omega)]
  exact u _ (o _ (by omega))

end Run
end SquareHP.Draw
