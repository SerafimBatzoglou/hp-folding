module

public import FccHP.VerifyTriple

/-! Decode every phase, dropping collisions on both outside
arrays. Even a wholly exceptional phase gives a valid packing. -/
@[expose] public section
namespace FccHP
open Seven
variable {g p bits : ℕ} {V : Type}
namespace Tripartite
variable {G : Tripartite V g} {i j l r u v : Inner g p}
  {x y a b e : Fin g} {t : Fin p}
  {c : Inner g p → Option (Side g p × Side g p)}

variable [DecidableEq V]

def phase (G : Tripartite V g) (c : Inner g p → Option (Side g p × Side g p))
    (t : Fin p) : Selection g :=
  fun x => (Thin.prune (G.verified c) (x,t)).map (fun pair => (pair.1.1,pair.2.1))

theorem phase_iff :
    G.phase c t x = some (a,b) ↔ Thin.prune (G.verified c) (x,t) = some ((a,t),(b,t)) := by
  rw [phase,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨l,r⟩,raw,eq⟩
    obtain ⟨_,hl,hr,_⟩ := verified_iff.mp (Thin.kept raw).1
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have el : (l.1,t) = l := Prod.ext rfl hl.symm
    have er : (r.1,t) = r := Prod.ext rfl hr.symm
    rw [el,er]
    exact raw
  · intro raw
    exact ⟨_,raw,rfl⟩

theorem phase_packing (G : Tripartite V g) (c : Inner g p → Option (Side g p × Side g p))
    (t : Fin p) : G.Packing (G.phase c t) := by
  constructor
  · intro i l r m
    exact (verified_iff.mp (Thin.kept (phase_iff.mp m)).1).2.2.2
  · intro i j ne l r l' r' h k
    have sep := Thin.disjoint (phase_iff.mp h) (phase_iff.mp k)
      (fun eq => ne (congrArg Prod.fst eq))
    exact ⟨fun eq => sep.1 (Prod.ext eq rfl),fun eq => sep.2 (Prod.ext eq rfl)⟩

def best (G : Tripartite V g) (c : Inner g p → Option (Side g p × Side g p)) : Selection g :=
  match (List.finRange p).argmax (fun t => (G.phase c t).size) with
  | some t => G.phase c t
  | none => fun _ => none

theorem best_packing (G : Tripartite V g) (c : Inner g p → Option (Side g p × Side g p)) :
    G.Packing (G.best c) := by
  unfold best
  split
  · exact G.phase_packing _ _
  · exact ⟨by simp,by simp⟩

theorem best_ge (G : Tripartite V g) (c : Inner g p → Option (Side g p × Side g p))
    (t : Fin p) : (G.phase c t).size ≤ (G.best c).size := by
  unfold best
  split
  · rename_i u eq
    exact List.le_of_mem_argmax (f := fun j => (G.phase c j).size)
      (List.mem_finRange t) (show _ = some u from eq)
  · rename_i eq
    have m := List.mem_finRange t
    rw [List.argmax_eq_none.mp eq] at m
    contradiction

end Tripartite
end FccHP
