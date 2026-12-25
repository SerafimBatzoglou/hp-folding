module

public import FccHP.AtReference

/-! Pull geometric exceptions back to edge-packet pairs and
bound the number of failures directly in terms of the fold. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits p g : ℕ}
variable {pos : 0 < bits} {w : Word} {o e d a b s : ℕ} {I : Type} {x y : Idx w}
variable {D : Family bits p g} {i j : Inner g p} {l r : Side g p}
  {z : Fin bits} {t : Test}
  {borrow : Inner g p → Tests w bits} {give : Side g p → Tests w bits}

namespace Family
variable {f : Fold w} {R T : ℕ}

/-- Auxiliary exception counts are retained to avoid any rounded division. -/
def Loss (bits g R T : ℕ) (f : Fold w) (n : ℕ) :=
  ∃ a b : ℕ,
    a * (T+1) ≤ f.deficit * (2*R+200*T+211)^3 * (T+1) +
        288 * ((hs w).card * (24*R+13)) * (2*R+1)^3 ∧
    b * (2*(R/1000)+1) ≤ (hs w).card * 12 * Fold.tipCost (cap bits) ∧
    n ≤ (a + b + 20*g) * (4*radius bits+1)^3

theorem exceptions (D : Family bits p g) (pos : 0 < bits)
    (f : Fold (D.word pos)) (R T : ℕ)
    (big : 10^12*radius bits ≤ R) (align : 100*R ≤ T) :
    ∃ B : Finset (Inner g p), Loss bits g R T f B.card ∧
      ∀ i, i ∉ B → f.Compares bits pos ((D.layout pos).middle.ref i) := by
  obtain ⟨E,F,G,c₁,c₂,c₃,cmp⟩ := D.comparisons pos f R T big align
  obtain ⟨B,le,good⟩ := (D.layout pos).pullback G
  exact ⟨B,⟨_,_,c₁,c₂,le.trans c₃⟩,fun i hi =>
    cmp _ (good i hi) (((D.layout pos).middle.at_ref i).2.2.1)⟩

structure Match (D : Family bits p g) (i : Inner g p) (l r : Side g p) : Prop where
  ab : (D.labels l).isAB = true
  bc : (D.labels r).isAB = false
  sameA : (D.pair i).1 = (D.labels l).first
  sameB : (D.labels l).second = (D.labels r).first
  sameC : (D.pair i).2 = (D.labels r).second

theorem Paid.matching (h : D.Paid pos f borrow give i l r) : D.Match i l r :=
  ⟨h.ab,h.bc,h.sameA,h.sameB,h.sameC⟩

theorem matching (D : Family bits p g) (pos : 0 < bits)
    (f : Fold (D.word pos)) (R T : ℕ)
    (big : 10^12*radius bits ≤ R) (align : 100*R ≤ T) :
    ∃ (B : Finset (Inner g p)) (L U : Inner g p → Side g p), Loss bits g R T f B.card ∧
      (∀ i, i ∉ B → D.Match i (L i) (U i) ∧ (D.layout pos).Close f i (L i) (U i)) ∧
      ∀ i j, i ∉ B → j ∉ B → i ≠ j →
        L i ≠ L j ∧ L i ≠ U j ∧ U i ≠ L j ∧ U i ≠ U j := by
  obtain ⟨B,loss,ok⟩ := D.exceptions pos f R T big align
  obtain ⟨bor,giv,h⟩ := (D.layout pos).book
  have all (i : Inner g p) : ∃ l r, i ∉ B →
      D.Paid pos f bor giv i l r ∧ (D.layout pos).Close f i l r := by
    by_cases b : i ∈ B
    · let dummy : Side g p := (⟨i.1.val,by omega⟩,i.2)
      exact ⟨dummy,dummy,fun n => (n b).elim⟩
    obtain ⟨l,r,a,c⟩ := h.at_reference f (ok i b)
    exact ⟨l,r,fun _ => ⟨a,c⟩⟩
  choose L U good using all
  exact ⟨B,L,U,loss,fun i m => ⟨(good i m).1.matching,(good i m).2⟩,
    fun i j m n ne => h.disjoint f ne (good i m).1 (good j n).1⟩

end Family
end FccHP.Seven
