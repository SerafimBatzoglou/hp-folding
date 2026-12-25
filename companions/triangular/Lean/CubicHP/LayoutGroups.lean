module

public import CubicHP.LayoutWindowSize

/-! Partition the real layer into a state prefix and one independently addressed block per tape cell. -/
@[expose] public section
namespace CubicHP.Wires.Layout

open Sim
variable {M : Computer} (E : Enumeration M) {n : ℕ} {X : Type}
  {p : Rates} {f : Pin M n → Expr X}

theorem layer_data {Y : Type} [DecidableEq Y] (g : Y → Expr X) (l : List Y) (m : ℕ)
    (ρ : X → ℕ) (δ δ' : Y → ℕ) :
    (layer g l m ρ δ).rows = (layer g l m ρ δ').rows := by
  induction l generalizing m δ δ' with
  | nil => rfl
  | cons a l ih =>
    simp only [layer]
    exact congrArg (_ ++ ·) (ih _ _ _)

def segment (g : Pin M n → Expr X) (m : ℕ) (ρ : X → ℕ) (i : Cell n) :=
  (layer g (columns M [i]) m ρ (fun _ => 0)).rows

theorem Prices.groups (h : Prices p f) (m : ℕ) (ρ : X → ℕ) (δ : Pin M n → ℕ)
    (k : ℕ) (le : k ≤ 2*n+1) :
    let l := (List.finRange (2*n+1)).take k
    (layer f (E.states.map Sum.inl ++ columns M l) m ρ δ).rows =
      (layer f (E.states.map Sum.inl) m ρ δ).rows ++
        l.flatMap (fun i => segment f (m + prior E p n i.val) ρ i) := by
  induction k with
  | zero => simp [show columns M ([] : List (Cell n)) = [] from rfl]
  | succ k ih =>
    let u := List.finRange (2*n+1)
    have lt : k < u.length := by simp only [u,List.length_finRange]; exact le
    have d : (u.take k).Nodup := by
      have e := List.take_append_drop k u
      have nd : (u.take k ++ u.drop k).Nodup := by rw [e]; exact List.nodup_finRange _
      exact (List.nodup_append.mp nd).1
    have mem : head n ∈ u.take k ↔ n < k := by
      rw [List.mem_take_iff_getElem]
      constructor
      · rintro ⟨j,hj,hj'⟩
        have t := congrArg Fin.val hj'
        simp [u,head] at t
        omega
      · intro t
        exact ⟨n,lt_min t (t.trans lt),by simp [u,head]⟩
    have eq : price f (E.states.map Sum.inl ++ columns M (u.take k)) =
        prior E p n (u[k].val) := by
      rw [price_add,h.prefix,h.region _ d,List.length_take,min_eq_left lt.le]
      simp only [prior,mem,show u[k].val = k by simp [u]]
    dsimp only
    rw [List.take_add_one,List.getElem?_eq_getElem lt,Option.toList_some,columns_append,
      ← List.append_assoc,layer_append]
    dsimp only
    rw [eq,ih (by omega),List.flatMap_append,List.flatMap_singleton,← List.append_assoc]
    exact congrArg (_ ++ ·) (layer_data _ _ _ _ _ _)

theorem Prices.ordered (h : Prices p f) (m : ℕ) (ρ : X → ℕ) (δ : Pin M n → ℕ) :
    (layer f (E.pins n) m ρ δ).rows =
      (layer f (E.states.map Sum.inl) m ρ δ).rows ++
      (List.finRange (2*n+1)).flatMap (fun i => segment f (m + prior E p n i.val) ρ i) := by
  have eq := h.groups E m ρ δ (2*n+1) le_rfl
  simp only [List.take_of_length_le (List.length_finRange (n := 2*n+1)).le] at eq
  exact eq

end CubicHP.Wires.Layout
