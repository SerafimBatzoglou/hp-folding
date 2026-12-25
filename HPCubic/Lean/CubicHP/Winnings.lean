module

public import CubicHP.Bridges

/-! Certificates for edges within one time interval, before joining
the arms. Their time coordinates are relative to that interval. -/
@[expose] public section
namespace CubicHP.Ratio.Weave
open Arm
noncomputable section

structure Hit (f : Line) (d : ℕ) (H : ℕ → Prop) (x : Edge) : Prop where
  bound : x.2 ≤ d
  gap : x.1 + 1 < x.2
  left : H x.1
  right : H x.2
  touch : Adj (f x.1) (f x.2)

def Wins (f : Line) (d : ℕ) (H : ℕ → Prop) (k : ℕ) :=
  ∃ E : Finset Edge, k ≤ E.card ∧ ∀ x ∈ E, Hit f d H x

variable {f g : Line} {d k m t n i : ℕ} {H G : ℕ → Prop}

theorem Wins.zero (f : Line) (d : ℕ) (H : ℕ → Prop) : Wins f d H 0 :=
  ⟨∅,Nat.zero_le _,by simp⟩

theorem Wins.direct (n : ℕ) (b : Bool) (i : ℕ) (q : 2 < d) (a : H 0) (c : H (d-1)) :
    Wins (ordinary n b i d) d H 1 := by
  refine ⟨{(0,d-1)},by simp,?_⟩
  intro x hx
  obtain rfl := Finset.mem_singleton.mp hx
  obtain ⟨l,z⟩ := ordinary_direct n b i q
  exact ⟨Nat.sub_le _ _,l,a,c,z⟩

theorem Wins.place (u : Wins f d H k) (n : ℕ) (b : Bool) (i : ℕ) :
    Wins (fun j => Weave.place n b i (f j)) d H k := by
  obtain ⟨E,q,v⟩ := u
  refine ⟨E,q,fun x hx => ?_⟩
  obtain ⟨l,z,a,c,p⟩ := v x hx
  exact ⟨l,z,a,c,place_adj _ _ _ p⟩

def offset (d : ℕ) (x : Edge) : Edge := (d+x.1,d+x.2)

theorem offset_injective (d : ℕ) : Function.Injective (offset d) := by
  rintro ⟨a,b⟩ ⟨c,e⟩ q
  simpa [offset] using q

/-- Consecutive intervals may share their endpoint. They cannot
share an edge, even if both certificates use that endpoint. -/
theorem Wins.append (u : Wins f d H k) (v : Wins g t G m)
    (p : ∀ j ≤ t, f (d+j) = g j) (q : ∀ j ≤ t, G j → H (d+j)) :
    Wins f (d+t) H (k+m) := by
  obtain ⟨E,e,he⟩ := u
  obtain ⟨F,z,hf⟩ := v
  have dis : Disjoint E (F.image (offset d)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,w,rfl⟩ := Finset.mem_image.mp hy
    have l : d+y.2 ≤ d := (he _ hx).bound
    have := (hf y w).gap
    omega
  refine ⟨E ∪ F.image (offset d),?_,?_⟩
  · rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ (offset_injective _)]
    omega
  intro x hx
  rcases Finset.mem_union.mp hx with h|h
  · obtain ⟨l,a,b,c,r⟩ := he x h
    exact ⟨by omega,a,b,c,r⟩
  obtain ⟨y,w,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨l,a,b,c,r⟩ := hf y w
  have j : y.1 ≤ t := by omega
  refine ⟨Nat.add_le_add_left l d,show d+y.1+1 < d+y.2 by omega,q _ j b,q _ l c,?_⟩
  change Adj (f (d+y.1)) (f (d+y.2))
  rwa [p _ j,p _ l]

/-- Local debts can be distributed over the individual intervals. -/
def Pays (r : Rail) (n : ℕ) (b : Bool) (H : ℕ → Prop) (goal : ℕ) :=
  ∃ pay : ℕ → ℕ, goal ≤ (∑ i ∈ Finset.range (n-1), pay i) + 269 ∧
    ∀ i, i+1 < n →
      Wins (r.piece n b i) (r.gap i) (fun j => H (r.mark i+j)) (pay i)

namespace Rail.OK
variable {r : Rail} {xs ys : Tags} {b : Bool}

theorem collect (h : r.OK n b xs ys) (c : Pays r n b H k) :
    ∃ m, k ≤ m+269 ∧ Wins (r.path n b) (r.span n) H m := by
  obtain ⟨pay,e,a⟩ := c
  have := h.size
  refine ⟨_,e,?_⟩
  suffices q : ∀ j < n, Wins (r.path n b) (r.mark j) H (∑ i ∈ Finset.range j, pay i) from
    q (n-1) (by omega)
  intro j u
  induction j with
  | zero =>
    rw [Finset.sum_range_zero]
    exact Wins.zero _ _ _
  | succ j ih =>
    rw [Finset.sum_range_succ,← h.marked u]
    exact (ih (by omega)).append (a j u) (fun _ => h.at_piece u) (fun _ _ z => z)

end Rail.OK
end
end CubicHP.Ratio.Weave
