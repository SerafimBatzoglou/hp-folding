module

public import FccHP.VerifierLift

/-! Exact presentation by graph constraints for every four-place Boolean network. -/
@[expose] public section
namespace FccHP.Verifier
open Iterate Protect
variable {V I X Y : Type} {n t N : ℕ}

namespace Net
variable (G : Net V I N)

theorem sound (f : G.system.Labeling) (h : G.system.accepts f) :
    G.accepts (G.decoded f) := by
  intro i
  let a := Iterate.get G.verts f
  have p (j : Fin 4) := (G.edge a (.inl i) j).mp
    ((indexed_holds G.verts G.edges G.graph (Sum.inl ∘ G.entry) f (.inl i,j)).mp (h _))
  have e : G.decoded f ∘ (G.rule i).name = booleans 4 (a (.inr (.inl i))) := by
    funext j
    exact congrArg Iterate.flag (p j).1
  rw [Rule.Holds,e]
  exact (p 0).2

def image (c : Bits N) := ∃ a, G.reads a = c ∧ G.accepts a

theorem present (h : 0 < N) (P : Bits N → Prop) (e : ∀ c, G.image c ↔ P c) :
    Exact G.system (fun c => P (booleans N c)) := by
  refine ⟨h,G.enough,?_,?_⟩
  · intro c hc
    obtain ⟨a,r,ok⟩ := (e _).mpr hc
    obtain ⟨f,q,g⟩ := G.complete a ok
    exact ⟨f,(booleans N).injective (q.trans r),g⟩
  intro f hf
  exact (e _).mp ⟨G.decoded f,(G.designated f).symm,G.sound f hf⟩

end Net
end FccHP.Verifier
