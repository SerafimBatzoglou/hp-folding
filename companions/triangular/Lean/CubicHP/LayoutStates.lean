module

public import CubicHP.LayoutRates

/-! Closed address of the last occurrence of each supported state, allowing repeated entries. -/
@[expose] public section
namespace CubicHP.Wires.Layout

open Sim
variable {M : Computer} (E : Enumeration M) {n : ℕ} {X : Type}
  {p : Rates} {f : Pin M n → Expr X}

theorem last_split {A : Type} [DecidableEq A] {x : A} {l : List A} (h : x ∈ l) :
    ∃ a b, l = a ++ x::b ∧ x ∉ b := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    by_cases e : x ∈ l
    · obtain ⟨a,b,t,g⟩ := ih e
      exact ⟨y::a,b,by rw [t]; rfl,g⟩
    · obtain rfl := (List.mem_cons.mp h).resolve_right e
      exact ⟨[],l,rfl,e⟩

def ordinal (q : ↥M.S) := E.states.length - E.states.reverse.idxOf q

theorem Prices.state_slot (h : Prices p f) (m : ℕ) (ρ : X → ℕ) (δ : Pin M n → ℕ)
    (q : ↥M.S) :
    (layer f (E.pins n) m ρ δ).locations (.inl q) =
      m + ordinal E q * p.q - 1 := by
  obtain ⟨l,r,e,u⟩ := last_split (E.covers q)
  have a : ordinal E q = l.length + 1 := by
    unfold ordinal
    rw [e,List.reverse_append,List.reverse_cons,List.append_assoc,
      List.idxOf_append_of_notMem (by simpa using u)]
    simp only [List.singleton_append,List.idxOf_cons_self,List.length_append,
      List.length_cons,List.length_reverse]
    omega
  change (layer f (E.states.map Sum.inl ++ columns M (List.finRange _)) m ρ δ).locations _ = _
  rw [layer_append]
  dsimp only
  rw [untouched _ _ _ _ _ _ (by simp [columns]),e,List.map_append,List.map_cons]
  rw [position _ _ _ _ _ _ _ (by simp [u]) (by rw [h.states]; exact p.qp)]
  rw [h.prefix,h.states,a,Nat.succ_mul l.length,Nat.add_assoc]

end CubicHP.Wires.Layout
