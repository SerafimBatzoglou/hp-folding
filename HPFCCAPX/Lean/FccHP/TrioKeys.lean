module

public import FccHP.TrioStream

/-! Physical support of a triangle. Each key belongs to a unique
strand, even when a donor changes from one test to the next. -/
@[expose] public section
namespace FccHP.Stack
open Route Seven Alphabet
variable {bits : ℕ} {pos : 0 < bits}
  {p d s t n e : ℕ} {u v a b c z : ℤ} {xs ys : List (Tag (period bits))}

def Rectangle (u v : ℤ) (n : ℕ) (k : Grid.Key) :=
  k.2.1 = u ∧ 0 ≤ k.1 ∧ k.1 < 2*(n:ℤ) ∧ k.1%2 = 0 ∧ v ≤ k.2.2 ∧ k.2.2 < v+7

def Slice (pos : 0 < bits) (u : ℤ) (d n : ℕ) (v : ℤ)
    (xs : List (Tag (period bits))) (I : Finset Grid.Key) :=
  (board pos).Traced I (enter pos u d 0 v) (leave pos u d n v) ((seven bits pos).strand xs)

theorem regions_disjoint {P Q : Lanes} {I J : Finset Grid.Key}
    (i : ∀ k, k ∈ I ↔ Region u d 0 n P k)
    (j : ∀ k, k ∈ J ↔ Region u d 0 n Q k)
    (dis : ∀ t z, ¬(P t z ∧ Q t z)) : Disjoint I J := by
  apply Finset.disjoint_left.mpr
  intro k l r
  obtain ⟨x,y,_,_,h,rfl⟩ := (i _).mp l
  obtain ⟨s,z,_,_,g,e⟩ := (j _).mp r
  simp [Name] at e
  have : s = x := by omega
  subst s
  have : z = y := by omega
  subst z
  exact dis _ _ ⟨h,g⟩

theorem Trio.split {X Y Z : List (Tag (period bits))} (h : Trio pos u v 0 n X Y Z) :
    ∃ I J K, Slice pos u 0 n (v+2) X I ∧ Slice pos u 0 n (v+3) Y J ∧
      Slice pos u 0 n (v+4) Z K ∧ Disjoint I J ∧ Disjoint I K ∧ Disjoint J K ∧
      ∀ k, k ∈ I ∪ J ∪ K ↔ Rectangle u v n k := by
  obtain ⟨P,Q,R,pack,⟨I,i,l⟩,⟨J,j,m⟩,⟨K,k,r⟩⟩ := h
  refine ⟨I,J,K,l,m,r,regions_disjoint i j (fun t z => (pack t z).2.1),
    regions_disjoint i k (fun t z => (pack t z).2.2.1),
    regions_disjoint j k (fun t z => (pack t z).2.2.2),?_⟩
  rintro ⟨x,y,z⟩
  rw [Finset.mem_union,Finset.mem_union,i,j,k]
  constructor
  · rintro ((⟨t,w,_,hi,h,e⟩|⟨t,w,_,hi,h,e⟩)|⟨t,w,_,hi,h,e⟩) <;>
      have ord := (pack t w).1.mp (by tauto) <;> simp [Name,Rectangle] at e ⊢ <;> omega
  · intro r
    simp only [Rectangle] at r
    let t := (x/2).toNat
    have m : t < n := by unfold t; omega
    have e : (x,y,z) = Name u 0 t z := by simp [Name,t]; omega
    rcases (pack t z).1.mpr r.2.2.2.2 with h|h|h
    · exact .inl (.inl ⟨t,z,by omega,m,h,e⟩)
    · exact .inl (.inr ⟨t,z,by omega,m,h,e⟩)
    · exact .inr ⟨t,z,by omega,m,h,e⟩

end FccHP.Stack
