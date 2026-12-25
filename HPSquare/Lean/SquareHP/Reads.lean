module

public import SquareHP.Run

/-! Absolute clock coordinates allow many segments to be assembled
    without changing the times of any intermediate H sites. -/
@[expose] public section
namespace SquareHP.Draw

def Reads (clock : ℕ → ℕ) (v : ℕ → Site) (a b : ℕ) (S : Site → Prop) : Prop :=
  ∃ f : ℕ → Site,
    (∀ i, a ≤ i → i ≤ b → f (clock i) = v i) ∧
    (∀ t, clock a ≤ t → t < clock b → Adj (f t) (f (t+1))) ∧
    (∀ t u, clock a ≤ t → t < u → u ≤ clock b → f t ≠ f u) ∧
    ∀ t, clock a ≤ t → t ≤ clock b → S (f t)

namespace Reads
variable {c : ℕ → ℕ} {v : ℕ → Site} {a b d n : ℕ} {S T U : Site → Prop}

theorem single (r : Run (v a) (v (a+1)) (n+1) S) (next : c (a+1) = c a+n) :
    Reads c v a (a+1) S := by
  obtain ⟨_,f,left,right,step,inj,inside⟩ := r
  rw [Nat.add_sub_cancel] at right
  refine ⟨fun t => f (t-c a),?_,?_,?_,?_⟩
  · intro i lo hi
    rcases (show i = a ∨ i = a+1 by omega) with rfl|rfl
    · simpa only [Nat.sub_self] using left
    simp only [next,Nat.add_sub_cancel_left,right]
  · intro t lo hi
    dsimp only
    rw [show t+1-c a = t-c a+1 by omega]
    exact step _ (by omega)
  · intro t u lo h hi
    exact inj _ _ (by omega) (by omega)
  intro t lo hi
  exact inside _ (by omega)

theorem join (r : Reads c v a b S) (s : Reads c v b d T)
    (ab : a ≤ b) (bd : b ≤ d) (time : Monotone c)
    (meet : ∀ p, S p → T p → p = v b)
    (left : ∀ p, S p → U p) (right : ∀ p, T p → U p) :
    Reads c v a d U := by
  obtain ⟨f,p,e,i,h⟩ := r
  obtain ⟨g,q,l,j,k⟩ := s
  let F (t) := if t ≤ c b then f t else g t
  have L (t) (w : t ≤ c b) : F t = f t := ite_eq_left w
  have R (t) (w : c b ≤ t) : F t = g t := by
    rcases w.eq_or_lt with rfl|lt
    · rw [L _ le_rfl,p b ab le_rfl,q b le_rfl bd]
    exact ite_eq_right (not_le.mpr lt)
  refine ⟨F,?_,?_,?_,?_⟩
  · intro t lo hi
    rcases le_total t b with a|a
    · exact (L _ (time a)).trans (p _ lo a)
    exact (R _ (time a)).trans (q _ a hi)
  · intro t lo hi
    by_cases a : t < c b
    · rw [L t a.le,L _ a]
      exact e t lo a
    rw [R t (by omega),R _ (by omega)]
    exact l t (by omega) hi
  · intro t u lo lt hi
    by_cases a : u ≤ c b
    · rw [L _ (by omega),L _ a]
      exact i _ _ lo lt a
    rw [R u (by omega)]
    by_cases w : c b ≤ t
    · rw [R _ w]
      exact j _ _ w lt hi
    rw [L _ (by omega)]
    intro eq
    have atJoin := meet _ (h t lo (by omega)) (eq.symm ▸ k u (by omega) hi)
    exact i t (c b) lo (by omega) le_rfl (atJoin.trans (p b ab le_rfl).symm)
  intro t lo hi
  rcases le_total t (c b) with a|a
  · rw [L _ a]; exact left _ (h _ lo a)
  rw [R _ a]; exact right _ (k _ a hi)

theorem transfer (r : Reads c v a b S) (g : Site → Site) (inj : Function.Injective g)
    (step : ∀ x y, Adj x y → Adj (g x) (g y)) (into : ∀ p, S p → T (g p)) :
    Reads c (g ∘ v) a b T := by
  obtain ⟨f,p,e,i,h⟩ := r
  exact ⟨g ∘ f,fun x l t => congrArg g (p x l t),fun x l t => step _ _ (e x l t),
    fun x y a b d eq => i x y a b d (inj eq),fun x l t => into _ (h x l t)⟩

end Reads
end SquareHP.Draw
