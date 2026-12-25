module

public import CubicHP.StackWalkPoints

/-! The exact acceptance predicate and coordinates for every candidate including the empty chain. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Walks

open Direction BinarySource

def ok (s : Word) (v : Candidate) :=
  correct v (s.length-1) ∧
    (∀ i j, point s v i = point s v j → i = j) ∧
    ∀ i j : Idx s, i.val+1 = j.val → Adj (point s v i) (point s v j)

instance (s : Word) (v : Candidate) : Decidable (ok s v) := by
  unfold ok
  infer_instance

theorem accepted {s : Word} {v : Candidate} {f : Fold s}
    (e : Direction.decode s v = some f) :
    ok s v ∧ f.pos = point s v := by
  cases a : parse v with
  | none => simp [Direction.decode,a] at e
  | some d =>
    have l : d.length = s.length-1 := by
      by_contra h
      simp [Direction.decode,a,h] at e
    obtain ⟨h,rfl⟩ := (parse_iff v (s.length-1) d).mp ⟨a,l⟩
    simp only [Direction.decode,a,Option.bind_eq_bind,Option.bind_some,dite_eq_left l] at e
    split at e
    · rename_i inj
      split at e
      · rename_i adj
        obtain rfl := Option.some.inj e
        exact ⟨⟨h,inj,adj⟩,rfl⟩
      · contradiction
    · contradiction

theorem valid_iff (s : Word) (v : Candidate) :
    (Direction.decode s v).isSome = true ↔ ok s v := by
  constructor
  · intro h
    obtain ⟨f,e⟩ := Option.isSome_iff_exists.mp h
    exact (accepted e).1
  · rintro ⟨h,inj,adj⟩
    obtain ⟨a,l⟩ := (parse_iff v (s.length-1) _).mpr ⟨h,rfl⟩
    unfold point at inj adj
    simp only [Direction.decode,a,Option.bind_eq_bind,Option.bind_some,dite_eq_left l,
      dite_eq_left inj,dite_eq_left adj]
    rfl

end CubicHP.Machine.Stack.Walks
