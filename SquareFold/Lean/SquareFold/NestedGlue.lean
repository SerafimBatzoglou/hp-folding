module

public import SquareFold.CloseTable
public import SquareFold.CloseBunch

/-! Prefix a chain by a block of matches. Only the first match of
the previous chain needs to be checked at the join. -/
@[expose] public section
namespace SquareFold.Swing.Near
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {A B : Finset ℤ} {d : Bool} {a c u v : ℤ}
    {s k : ℕ}

def Edge (d : Bool) (a c : ℤ) (m : Matchup) : Prop :=
  m.direct = d ∧ a+(if d then 2 else 0) ≤ m.x ∧ m.y+(if d then 0 else 2) ≤ c ∧
    (m.x-a)%2 = 0 ∧ (c-m.y)%2 = 0

def Strand (b : Board w) (d : Bool) (a c : ℤ) (s : ℕ) : Prop :=
  ∃ L : List Matchup, (∀ m ∈ L, m.Close b) ∧ L.Pairwise Approach ∧ L.length = s ∧
    ∀ m, L.head? = some m → Edge d a c m

theorem Strand.zero : Strand b d a c 0 := ⟨[],by simp⟩

theorem Strand.size (p : Strand b d a c s) : ChainSize b s := by
  obtain ⟨L,h,q,e,_⟩ := p
  exact ⟨L,h,q,e⟩

theorem Strand.prepend (p : Strand b (!d) u v s) (left : Row b d A) (right : Row b (!d) B)
    (nk : 0 < k) (sz : min A.card B.card = k)
    (shape : ∀ x ∈ A, ∀ y ∈ B, x+2 ≤ y ∧ (y-x)%2 = 0 ∧ y+4 ≤ x+b.n)
    (edge : ∀ x ∈ A, ∀ y ∈ B, Edge d a c ⟨d,x,y⟩)
    (step : s ≠ 0 → ∀ x ∈ A, ∀ y ∈ B, ∀ m, Edge (!d) u v m → Approach ⟨d,x,y⟩ m) :
    Strand b d a c (k+s) := by
  obtain ⟨L,good,chain,len,first⟩ := p
  have val : ∀ m ∈ zipEnds d A B, m.Close b := by
    intro m i
    obtain ⟨e,l,r⟩ := mem i
    obtain ⟨h,j,k⟩ := shape _ l _ r
    exact ⟨by rw [e]; exact left.hits _ l,by rw [e]; exact right.hits _ r,⟨h,j⟩,k⟩
  have run : (zipEnds d A B ++ L).Pairwise Approach := by
    refine List.pairwise_append.mpr ⟨ordered left right,chain,?_⟩
    rintro ⟨i,x,y⟩ m
    obtain ⟨rfl,l,r⟩ := mem m
    cases L with
    | nil => simp
    | cons t tail =>
      have h := step (by simp at len; omega) _ l _ r t (first t rfl)
      intro q j
      rcases List.mem_cons.mp j with rfl|g
      · exact h
      exact trans h ((List.pairwise_cons.mp chain).1 _ g)
  have count : (zipEnds d A B).length = k := (Swing.size d A B).trans sz
  refine ⟨_,fun _ i => (List.mem_append.mp i).elim (val _) (good _),run,?_,?_⟩
  · rw [List.length_append,count,len]
  rintro ⟨i,x,y⟩ h
  have j : (⟨i,x,y⟩ : Matchup) ∈ zipEnds d A B := by
    apply List.mem_of_mem_head?
    rw [List.head?_append] at h
    cases z : zipEnds d A B with
    | nil => simp [z] at count; omega
    | cons t ts => simpa [z] using h
  obtain ⟨rfl,l,r⟩ := mem j
  exact edge _ l _ r

end SquareFold.Swing.Near
