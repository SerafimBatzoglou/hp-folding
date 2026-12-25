module

public import FccHP.TemplateMap

/-! Compute four queried slots and all answer tests on two formal endpoints and a single formal edge. Substitute the real names only at the end. -/
@[expose] public section
namespace FccHP.Template
open Table Table.Network
variable {V W I A : Type}

def single (R : A × A → Bit) : Network Bool Unit A :=
  ⟨fun _ => false,fun _ => true,fun _ => R⟩

def put (u : Bool → V) (i : I) : Slot Bool Unit A → Slot V I A
  | .inl (b,x) => .inl (u b,x)
  | .inr (_,x) => .inr (i,x)

variable (p : Pins V A) (u : Bool → V) (i : I)

theorem slot (z : Slot Bool Unit A) :
    put u i (raw (p ∘ u) z) = raw p (put u i z) := by
  rcases z with ⟨b,x⟩|⟨_,x⟩
  · by_cases h : (p (u b)).isSome = true <;> simp [raw,h,put]
  rfl

theorem bit (z : Slot Bool Unit A) (b : Bit) :
    convert (p ∘ u) z b = convert p (put u i z) b := by
  rcases z with ⟨_,_⟩|⟨_,_⟩ <;> rfl

def endpoints (G : Network V I A) (i : I) : Bool → V
  | false => G.left i
  | true => G.right i

theorem localize (G : Network V I A) (s : Schedule A A) :
    G.issue p (i,s) = rename (put (endpoints G i) i)
      ((single (G.test i)).issue (p ∘ endpoints G i) ((),s)) := by
  let v := endpoints G i
  have h := query (put v i) ((single (G.test i)).loc ()) (G.test i) s
  change _ = (G.loc i).query (G.test i) s at h
  simp only [issue,show (single (G.test i)).test () = G.test i from rfl,← h,rename]
  congr 1
  · funext j
    exact (slot p v i _).symm
  funext a
  apply congrArg
  funext j
  exact (bit p v i _ _).symm
end FccHP.Template
