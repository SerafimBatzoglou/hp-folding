module

public import FccHP.FlagCharge

/-! From a tripartite graph and a common code to the six groups
of endpoint streams. Both endpoints use the same first middle. -/
@[expose] public section
namespace FccHP
open Seven
variable {g p bits : ℕ} {V : Type}
namespace Tripartite
variable {G : Tripartite V g} {i j l r u v : Inner g p}
  {x y a b e : Fin g} {t : Fin p}
  {c : Inner g p → Option (Side g p × Side g p)}
variable {B : Finset (Inner g p)} {W : Finset (Endpoint g p)}
  {D : Family bits p g} {w : Word} {f : Fold w}
  {code : V → Fin p → Bits bits}

def encode (code : V → Fin p → Bits bits) (E : Fin g → V × V) : EdgeData bits p g :=
  fun i z => (code (E i).1 z,code (E i).2 z)

def family (G : Tripartite V g) (code : V → Fin p → Bits bits) : Family bits p g :=
  ⟨encode code G.ab,encode code G.bc,encode code G.ac⟩

def ends (G : Tripartite V g) : Occurrence g p → V × V
  | .inl i => G.ac i.1
  | .inr l => if h : l.1.val < g then G.ab ⟨l.1.val,h⟩ else G.bc ⟨l.1.val-g,by omega⟩

def name (G : Tripartite V g) (x : Endpoint g p) :=
  if x.2 then (G.ends x.1).2 else (G.ends x.1).1

def time (x : Endpoint g p) : Fin p := Sum.elim Prod.snd Prod.snd x.1

def symbol (G : Tripartite V g) (code : V → Fin p → Bits bits) (x : Endpoint g p) :=
  code (G.name x) (time x)

variable {pos : 0 < bits}

def atSite (h : D.Layout pos w) (f : Fold w) (x : Endpoint g p) :=
  f.pos (Sum.elim h.middle.ref h.sides.ref x.1)

def Consistent (G : Tripartite V g) (code : V → Fin p → Bits bits)
    (h : (G.family code).Layout pos w) (f : Fold w) (W : Finset (Endpoint g p)) :=
  ∀ x y : Endpoint g p, x ∉ W → y ∉ W →
    atSite h f y ∈ box (2*Alphabet.radius bits) (atSite h f x) →
    G.symbol code x = G.symbol code y → G.name x = G.name y ∧ time x = time y

theorem ends_ab (G : Tripartite V g) (l : Inner g p) :
    G.ends (.inr (abKey l)) = G.ab l.1 := by simp [ends,abKey,l.1.isLt]

theorem ends_bc (G : Tripartite V g) (r : Inner g p) :
    G.ends (.inr (bcKey r)) = G.bc r.1 := by simp [ends,bcKey]

theorem ab_decode {z : Side g p} (m : (D.labels z).isAB = true) :
    ∃ l, z = abKey l := by
  by_cases b : z.1.val < g
  · exact ⟨(⟨z.1.val,b⟩,z.2),rfl⟩
  simp [Family.labels,Family.outer,b] at m

theorem bc_decode {z : Side g p} (m : (D.labels z).isAB = false) :
    ∃ r, z = bcKey r := by
  by_cases b : z.1.val < g
  · simp [Family.labels,Family.outer,b] at m
  exact ⟨(⟨z.1.val-g,by omega⟩,z.2),Prod.ext (Fin.ext (by dsimp [bcKey]; omega)) rfl⟩

end Tripartite
end FccHP
