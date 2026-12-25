module

public import SquareFold.Quad

/-! Covering all spacings by one or two two-rung templates. The second
test uses the upper bound already proved from H-site occupancy. -/
@[expose] public section
namespace SquareFold.Circle

variable {n : ℕ} {c : Fin n → Bool} {g : Fin n → ℕ}

theorem lost_le (g : Fin n → ℕ) {l : List (Fin n)} (uniq : l.Nodup) :
    lost g l ≤ units g := by
  unfold lost units
  rw [← List.toFinset_card_of_nodup (uniq.filter _)]
  apply Finset.card_le_card
  intro i hi
  have h := (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq_of_beq h⟩

inductive Cover (n : ℕ) where
  | one (q : Quad n)
  | pair (q r : Quad n)
deriving Repr

namespace Cover

def test (c : Fin n → Bool) : Cover n → Prop
  | one q => q.Good c ∧ 3 + (q.exposed c).length ≤ q.power c
  | pair q r => q.Good c ∧ r.Good c ∧ (q.exposed c ++ r.exposed c).Nodup ∧
      n ≤ 7 ∧ n+1 ≤ q.power c + r.power c

instance (c : Fin n → Bool) (a : Cover n) : Decidable (test c a) := by
  cases a <;> simp only [test] <;> infer_instance

theorem bounds {j : ℕ} (v : valid 3 j c g) (h : j ≤ 2) :
    need 3 j (units g) ≤ 3 ∧ (n ≤ 7 → 2*need 3 j (units g) + units g ≤ n+2) := by
  have eq := v.1
  have le := v.2.2.2.2
  have r6 : rim 6 = 5 := by
    have a := rim_le 6 5
    have b := rim_le 6 4
    omega
  have r7 : rim 7 = 6 := by
    have a := rim_le 7 6
    have b := rim_le 7 5
    omega
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
    simp only [need,adjusted,rungTarget] <;> norm_num [r6,r7] <;> omega

theorem adequate {j : ℕ} (v : valid 3 j c g) (hj : j ≤ 2) (a : Cover n) (h : test c a) :
    ∃ p : Plan n, p.accepts g = true ∧ need 3 j (units g) ≤ p.value g := by
  obtain ⟨cap,dbl⟩ := bounds v hj
  cases a with
  | one q =>
    obtain ⟨ok,s⟩ := h
    obtain ⟨b,p⟩ := Quad.works v ok
    have l : lost g (q.exposed c) ≤ (q.exposed c).length := List.length_filter_le _ _
    exact ⟨_,b,by omega⟩
  | pair q r =>
    obtain ⟨ok,ok',uniq,small,z⟩ := h
    obtain ⟨b,p⟩ := Quad.works v ok
    obtain ⟨b',p'⟩ := Quad.works v ok'
    have u := lost_le g uniq
    rw [lost_append] at u
    have := dbl small
    by_cases hit : need 3 j (units g) ≤ (q.plan c).value g
    · exact ⟨_,b,hit⟩
    exact ⟨_,b',by omega⟩

end Cover

def three (a b d : Fin n) (i : Fin n) : Bool :=
  decide (i=a ∨ i=b ∨ i=d)

theorem three_ranks (h : (Finset.univ.filter fun i => c i = true).card = 3) :
    ∃ a b d : Fin n, a < b ∧ b < d ∧ c = three a b d := by
  let s := Finset.univ.filter fun i => c i = true
  let f := s.orderEmbOfFin h
  let a := f 0
  let b := f 1
  let d := f 2
  have l : a < b := f.strictMono (by decide : (0:Fin 3)<1)
  have r : b < d := f.strictMono (by decide : (1:Fin 3)<2)
  have sub : ({a,b,d} : Finset (Fin n)) ⊆ s := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> exact s.orderEmbOfFin_mem h _
  have eq : ({a,b,d} : Finset (Fin n)) = s := by
    apply Finset.eq_of_subset_of_card_le sub
    have num := Finset.card_eq_three.mpr
      (show ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ({a,b,d} : Finset (Fin n)) = {x,y,z}
        from ⟨a,b,d,l.ne,(l.trans r).ne,r.ne,rfl⟩)
    exact h.le.trans num.ge
  refine ⟨a,b,d,l,r,?_⟩
  funext i
  have e : i ∈ s ↔ i ∈ ({a,b,d} : Finset (Fin n)) := by rw [eq]
  simp only [s,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
    Finset.mem_singleton] at e
  simp [three,← e]

end SquareFold.Circle
