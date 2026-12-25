module

public import SquareFold.MarkedBonus

/-! The ten input labels and the ordinary bonus in matched_edges.py.
The closed table check is over both labels, including unmarked units. -/
@[expose] public section
namespace SquareFold.Units.Tag

abbrev T := Fin 10

def code (s t : Finset ℤ) (x : ℤ) : T :=
  if x ∈ pairs s then
    let shortEntry := x-2 ∈ s
    if x ∈ marks s t then
      if x+2 ∈ marks s t then (if shortEntry then 9 else 8)
      else (if shortEntry then 5 else 4)
    else if x+2 ∈ marks s t then (if shortEntry then 7 else 6)
      else (if shortEntry then 2 else 1)
  else if x ∈ marks s t then 3 else 0

def reduced (i : T) : ℕ := if i = 8 then 4 else if i = 9 then 7 else i.val

def bonus (a b : T) : ℤ :=
  let i := reduced a
  let j := reduced b
  if 8 ≤ a ∧ 8 ≤ b then 2
  else if i = 3 ∨ j = 3 then (if 3 ≤ min i j then 2 else 0)
  else if min i j = 0 then 0
  else if i = 4 ∨ j = 4 then
    if (i = 4 ∨ i = 5 ∨ i = 7) ∧ (j = 4 ∨ j = 5 ∨ j = 7) then 2 else 1
  else if 5 ≤ min i j ∧ ¬ ((i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5)) then 1 else 0

def terminal (i j : T) : ℤ := if i = 3 ∨ j = 3 ∨ (8 ≤ i ∧ 8 ≤ j) then 4 else 3

abbrev full (i : T) := i = 8 ∨ i = 9
abbrev initial (i : T) := full i ∨ i = 3 ∨ i = 4 ∨ i = 5
abbrev longFirst (i : T) := i = 3 ∨ i = 4
abbrev secondOnly (i : T) := i = 6 ∨ i = 7

abbrev one (i j : T) :=
  (initial i ∧ initial j) ∨
  (secondOnly i ∧ (full j ∨ longFirst j)) ∨
  ((full i ∨ longFirst i) ∧ secondOnly j) ∨
  (secondOnly i ∧ secondOnly j)

abbrev two (i j : T) :=
  (full i ∧ full j) ∨ (longFirst i ∧ initial j) ∨
  ((full i ∨ i = 5) ∧ longFirst j) ∨ (i = 8 ∧ j = 5) ∨ (i = 5 ∧ j = 8)

theorem table : ∀ i j : T, 0 ≤ bonus i j ∧ (one i j → 1 ≤ bonus i j) ∧
    (two i j → 2 ≤ bonus i j) ∧ 3 ≤ terminal i j ∧
    (full i ∧ full j → terminal i j = 4) := by decide +kernel

variable {s t : Finset ℤ} {x : ℤ}

theorem full_tag (h : x ∈ both s t) : full (code s t x) := by
  obtain ⟨a,p,m⟩ := Finset.mem_filter.mp h
  simp only [code,p,(Finset.mem_filter.mp a).1,m,↓reduceIte]
  split <;> decide

theorem long_full_tag (h : x ∈ longBoth s t) : code s t x = 8 := by
  obtain ⟨b,e⟩ := Finset.mem_filter.mp h
  obtain ⟨a,p,m⟩ := Finset.mem_filter.mp b
  simp only [code,p,(Finset.mem_filter.mp a).1,m,e,↓reduceIte]

theorem short_tag (h : x ∈ short s t) : code s t x = 5 := by
  obtain ⟨a,e⟩ := Finset.mem_filter.mp h
  obtain ⟨f,no⟩ := Finset.mem_filter.mp a
  obtain ⟨m,hx⟩ := Finset.mem_filter.mp f
  have p : x ∈ pairs s := by
    by_contra bad
    exact hx ((criterion _ _).mpr ⟨e,by rw [show x-2+2=x by omega]; exact
      ⟨(Finset.mem_filter.mp m).1,bad⟩⟩)
  have last : x+2 ∉ marks s t := fun k => no ⟨p,k⟩
  simp only [code,p,m,last,e,↓reduceIte]

theorem long_tag (h : x ∈ long s t) : longFirst (code s t x) := by
  obtain ⟨a,e⟩ := Finset.mem_filter.mp h
  obtain ⟨f,no⟩ := Finset.mem_filter.mp a
  have m := (Finset.mem_filter.mp f).1
  by_cases p : x ∈ pairs s
  · have last : x+2 ∉ marks s t := fun k => no ⟨p,k⟩
    simp only [code,p,m,last,e,↓reduceIte]
    decide
  simp only [code,p,m,↓reduceIte]
  decide

theorem first_tag (h : x ∈ firsts s t) : initial (code s t x) := by
  by_cases b : x ∈ pairs s ∧ x+2 ∈ marks s t
  · exact Or.inl (full_tag (Finset.mem_filter.mpr ⟨h,b⟩))
  have f : x ∈ firstOnly s t := Finset.mem_filter.mpr ⟨h,b⟩
  by_cases e : x-2 ∈ s
  · exact Or.inr (Or.inr (Or.inr (short_tag (Finset.mem_filter.mpr ⟨f,e⟩))))
  rcases long_tag (Finset.mem_filter.mpr ⟨f,e⟩) with a|a
  · exact Or.inr (Or.inl a)
  exact Or.inr (Or.inr (Or.inl a))

theorem late_tag (h : x ∈ Bonus.late s t) : secondOnly (code s t x) := by
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨sec,no⟩ := Finset.mem_filter.mp hz
  obtain ⟨a,p⟩ := Finset.mem_filter.mp sec
  simp only [code,p,no,show z-2+2=z by omega,a,↓reduceIte]
  split <;> decide

end SquareFold.Units.Tag
