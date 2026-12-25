module

public import FccHP.GraphRowQueries

/-! A four-query check commutes with arbitrary relabeling of the locations, including collisions. -/
@[expose] public section
namespace FccHP.Template
open Table Table.Network
variable {V W I A : Type}

def rename (f : V → W) (q : Query V) : Query W :=
  ⟨f ∘ q.atBit,q.check⟩

def move (f : V → W) (l : Locations A A V) : Locations A A W :=
  ⟨f ∘ l.left,f ∘ l.right,f ∘ l.aux⟩

theorem arbitrary (f : V → W) (a b c d : V) (p r : Bit → Bit → Bit → Bit → Bit) :
    rename f (ask a b c d p r) = ask (f a) (f b) (f c) (f d) p r := by
  unfold rename
  apply congrArg (fun h => Query.mk h _)
  funext i
  fin_cases i <;> rfl

theorem query (f : V → W) (l : Locations A A V) (R : A × A → Bit) (s : Schedule A A) :
    rename f (l.query R s) = (move f l).query R s := by
  obtain ⟨a,b,y⟩ := s
  fin_cases a <;> fin_cases b <;> apply arbitrary
end FccHP.Template
