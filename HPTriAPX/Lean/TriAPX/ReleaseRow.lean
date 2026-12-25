module
public import TriAPX.HostScore

/-! A release row pair and the approach to the top row.
Width zero and either parity of the extra step count are permitted. -/
@[expose] public section
namespace TriAPX.Thin
variable {e h w b : ℤ} {z : Site}

def zig (e h w i : ℤ) : Site :=
  if i ≤ w then (e+i,h+2)
  else if i ≤ 2*w+1 then (e+2*w+1-i,h+1)
  else (e,h)

def pair (e h w : ℤ) (a : 0 ≤ w) : Route where
  len := 2*w+2
  atTime := zig e h w
  nonneg := by omega
  step i l r := by
    unfold zig
    split_ifs <;> simp [Adj,dirs] <;> omega
  simple i l r j s t eq := by
    unfold zig at eq
    split_ifs at eq <;> simp at eq <;> omega

theorem pair_ends (e h : ℤ) (a : 0 ≤ w) :
    (pair e h w a).start = (e,h+2) ∧ (pair e h w a).finish = (e,h) := by
  simp only [pair,Route.start,Route.finish,zig]
  split_ifs <;> simp <;> omega

theorem pair_sites {a : 0 ≤ w} (m : (pair e h w a).visits z) :
    e ≤ z.1 ∧ z.1 ≤ e+w ∧ h ≤ z.2 ∧ z.2 ≤ h+2 ∧ (z.2 = h → z.1 = e) := by
  obtain ⟨i,l,r,rfl⟩ := m
  simp only [pair,zig] at r ⊢
  split_ifs <;> simp <;> omega

def up (e h b i : ℤ) : Site :=
  if i ≤ 1 then (-e,i)
  else if i ≤ 1+b then (-e-1,1)
  else if i ≤ h+b then (-e,i-b)
  else (-e+(i-(h+b)),h)

def approach (e h b : ℤ) (p : 0 < e) (q : 2 ≤ h) (l : 0 ≤ b) (r : b ≤ 1) : Route where
  len := h+b+2*e
  atTime := up e h b
  nonneg := by omega
  step i s t := by
    unfold up
    split_ifs <;> simp [Adj,dirs] <;> omega
  simple i s t j x y eq := by
    unfold up at eq
    split_ifs at eq <;> simp at eq <;> omega

theorem approach_ends (p : 0 < e) (q : 2 ≤ h) (l : 0 ≤ b) (r : b ≤ 1) :
    (approach e h b p q l r).start = (-e,0) ∧ (approach e h b p q l r).finish = (e,h) := by
  simp only [approach,Route.start,Route.finish,up]
  split_ifs <;> simp <;> omega

theorem approach_sites {p : 0 < e} {q : 2 ≤ h} {l : 0 ≤ b} {r : b ≤ 1}
    (m : (approach e h b p q l r).visits z) :
    -e-1 ≤ z.1 ∧ z.1 ≤ e ∧ 0 ≤ z.2 ∧ z.2 ≤ h ∧
    (z.2 = 0 → z.1 = -e) ∧ (z.1 = e → z.2 = h) := by
  obtain ⟨i,s,t,rfl⟩ := m
  simp only [approach,up] at t ⊢
  split_ifs <;> simp <;> omega

end TriAPX.Thin
