module
public import TriAPX.GapLoss

/-! Directed edges of a full two-row strip of a pair of triples. -/
@[expose] public section
namespace TriAPX.Strip
variable {j : ℕ}

def onRows (j : ℕ) (z : Site) :=
  0 ≤ z.1 ∧ z.1 ≤ 2*(j : ℤ)+2 ∧ (z.2 = 0 ∨ z.2 = 1)

/-- Vertical edges at all columns, two horizontal edges and one diagonal per gap. -/
abbrev Link (j : ℕ) := Fin (2*j+3) ⊕ (Fin (2*j+2) × Fin 3)

def src : Link j → Site
  | .inl i => (i.val,0)
  | .inr (i,t) => (i.val,if t = 2 then 1 else 0)

def dst : Link j → Site
  | .inl i => (i.val,1)
  | .inr (i,t) => ((i.val : ℤ)+1,if t = 0 then 0 else 1)

theorem links (j : ℕ) : Fintype.card (Link j) = 8*j+9 := by
  simp only [Link,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  omega

theorem good (x : Link j) : onRows j (src x) ∧ onRows j (dst x) ∧
    Adj (src x) (dst x) ∧ (src x).1+(src x).2 < (dst x).1+(dst x).2 := by
  rcases x with i|⟨i,t⟩
  · simp [src,dst,onRows,Adj,dirs]
    omega
  fin_cases t <;> simp [src,dst,onRows,Adj,dirs] <;> omega

theorem unique {x y : Link j} (a : src x = src y) (b : dst x = dst y) : x = y := by
  rcases x with i|⟨i,t⟩ <;> rcases y with k|⟨k,u⟩
  · simp [src] at a
    exact congrArg Sum.inl (Fin.ext a)
  · simp [src,dst] at a b
    omega
  · simp [src,dst] at a b
    omega
  fin_cases t <;> fin_cases u <;> simp [src,dst] at a b ⊢ <;> exact Fin.ext a

abbrev Arc (j : ℕ) := Link j × Bool

def fromPt (x : Arc j) := if x.2 then src x.1 else dst x.1
def toPt (x : Arc j) := if x.2 then dst x.1 else src x.1

theorem endpoints (x : Arc j) :
    onRows j (fromPt x) ∧ onRows j (toPt x) ∧ Adj (fromPt x) (toPt x) := by
  obtain ⟨a,b,c,_⟩ := good x.1
  unfold fromPt toPt
  split
  · exact ⟨a,b,c⟩
  exact ⟨b,a,c.symm⟩

theorem identify {x y : Arc j} (a : fromPt x = fromPt y) (b : toPt x = toPt y) : x = y := by
  rcases x with ⟨x,_|_⟩ <;> rcases y with ⟨y,_|_⟩ <;> simp [fromPt,toPt] at a b ⊢
  · exact unique b a
  · have h := (good x).2.2.2
    rw [a,b] at h
    exact (lt_asymm h (good y).2.2.2).elim
  · have h := (good x).2.2.2
    rw [a,b] at h
    exact (lt_asymm h (good y).2.2.2).elim
  exact unique a b

end TriAPX.Strip
