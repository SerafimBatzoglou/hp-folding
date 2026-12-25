module

public import SquareHP.Spelled
public import SquareHP.FanBundle

/-! Two uses of the same trace. Keep a printed section in rank order
    or reletter a whole interval whose internal columns may be lost. -/
@[expose] public section
namespace SquareHP.Draw
variable {c : Times} {E : Finset ℕ} {a b : ℕ} {x y : Ports} {S : Regions}
    {v : Positions} {n : Costs}

theorem Ribbon.bundle (h : Ribbon c v a b S) (ord : a ≤ b)
    (time : ∀ r, r ≤ 4 → c r b = c r a+n r)
    (ports : ∀ r, r ≤ 4 → v r a = x r ∧ v r b = y r) : Bundle x y n S := by
  refine ⟨?_,h.exclusive⟩
  intro r i
  rw [← (ports r i).1,← (ports r i).2]
  exact (h.lane r i).run ord (time r i)

theorem Bundle.reclock (h : Bundle x y n S) (ord : a ≤ b)
    (time : ∀ r, r ≤ 4 → c r b = c r a+n r)
    (lost : ∀ k, a < k → k < b → k ∈ E) (p : Rack x) (q : Rack y) :
    Spelled c E a b x y S := by
  have each (r : ℕ) (i : r ≤ 4) := (h.lane r i).reletter (time r i)
  choose! v read ends using each
  refine ⟨ord,v,⟨read,h.exclusive⟩,ends,?_⟩
  intro k l u safe r i
  rcases l.eq_or_lt with eq|lt
  · rw [← eq,(ends r i.le).1,(ends (r+1) i).1]
    exact p r i
  have e := u.eq_or_lt.resolve_right (fun t => safe (lost k lt t))
  rw [e,(ends r i.le).2,(ends (r+1) i).2]
  exact q r i

theorem east_rack (a b : ℤ) : Rack (eastPort a b) := by
  intro r _
  apply neighbor
  dsimp only [eastPort]
  omega

theorem west_rack (a b : ℤ) : Rack (westPort a b) := by
  intro r _
  apply neighbor
  dsimp only [westPort]
  omega

theorem south_rack (a b : ℤ) : Rack (southPort a b) := by
  intro r _
  apply neighbor
  dsimp only [southPort]
  omega

end SquareHP.Draw
