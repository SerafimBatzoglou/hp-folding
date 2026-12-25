module

public import SquareFold.ShortEighth
public import SquareFold.PublicDecode

/-! A named Boolean function for the 12-crossing row optimization.
The polynomial-time theorem concerns its input and output, independently
of how Lean evaluates the specification. -/
@[expose] public section
namespace SquareFold
open SquareHP CubicHP.Machine NPComplete.CookLevin

def algorithm (s : List Bool) : List Bool :=
  binary (Sweep.Code.answer 12 (Bits.word s))

theorem algorithm_poly : Nonempty (TM0ComputableInPolyTime id id algorithm) := by
  obtain ⟨tm⟩ := Sweep.Time.poly 12
  refine ⟨⟨tm.toTM0ComputableAux,tm.time,?_⟩⟩
  intro s
  have h := tm.outputsFun (Bits.word s)
  rw [Bits.back] at h
  exact h

theorem Sweep.enough12 (small : Circle.Short.Through 60) : Sweep.Code.Enough 12 := by
  intro w
  by_cases l : budget w ≤ 60
  · exact Sweep.short_comparison small w l
  exact Sweep.remaining_middle Sweep.sixtyOne Sweep.sixtyFour w (by omega)

theorem algorithm_of_short (small : Circle.Short.Through 60) (s : List Bool) :
    Public.result s.get (algorithm s) := by
  suffices ∀ w, Public.result (input w).get (binary (Sweep.Code.answer 12 w)) by
    exact (congrArg (fun v : List Bool => Public.result v.get (algorithm s))
      (Bits.back s)).mp (this (Bits.word s))
  intro w
  apply (Public.names w _).mpr
  obtain ⟨p,ok,l,win⟩ := Sweep.Code.rounded (Sweep.enough12 small) w
  obtain ⟨ins,zero⟩ := Public.read_walk ok
  obtain ⟨q,g,h⟩ := (Bits.greatest w).1
  refine ⟨p.pos,l,zero,ins,?_,q,g,?_,?_⟩
  · simp only [binary,List.length_map,Binary.size ok]
  · intro r legalR
    rw [Public.count,Public.count,h]
    exact (Bits.greatest w).2 _ ⟨r,legalR,rfl⟩
  rw [Public.count,Public.count,h]
  exact win

end SquareFold
