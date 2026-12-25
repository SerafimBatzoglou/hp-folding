module

public import SquareFold.ShortNinth

/-! Beyond one third for square-lattice HP folding.
One uniform polynomial-time algorithm for all finite binary words. -/
@[expose] public section
namespace SquareFold

theorem certified : Certified :=
  Sweep.from_short Circle.Short.through60

theorem binary_guarantee : Bits.Guarantee :=
  Bits.of_certified certified

/-- The exact algorithm with the attaining optimum and ceiling in its specification. -/
theorem algorithm_correct (s : List Bool) : Public.result s.get (algorithm s) :=
  algorithm_of_short Circle.Short.through60 s

/-- The tape positions give a legal walk and compete against all possible starts. -/
theorem decoded_approximation (s : List Bool) :
    (Public.parse (algorithm s)).isSome ∧
    Public.walk (Public.position (n := s.length) (algorithm s)) ∧
    ∀ q, Public.walk q →
      (69 * Public.score s.get q + 199) / 200 ≤ Public.score s.get (Public.position (algorithm s)) :=
  Public.actual (algorithm_correct s)

/-- The square-lattice HP approximation theorem with polynomial time on Boolean tapes. -/
theorem beyond_one_third : Public.Theorem :=
  ⟨algorithm, algorithm_poly, algorithm_correct⟩

end SquareFold
