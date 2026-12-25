module

public import FccHP.Tripartite

/-! The triangle test rejects wrong side indices, mixed phases
and inconsistent endpoints. It runs even on arbitrary proposals. -/
@[expose] public section
namespace FccHP
open Seven
variable {g p bits : ℕ} {V : Type}
namespace Tripartite
variable {G : Tripartite V g} {i j l r u v : Inner g p}
  {x y a b e : Fin g} {t : Fin p}
  {c : Inner g p → Option (Side g p × Side g p)}

variable [DecidableEq V]

def check (G : Tripartite V g) (i : Inner g p) (l r : Side g p) :
    Option (Inner g p × Inner g p) :=
  if h : l.1.val < g ∧ g ≤ r.1.val then
    let a : Fin g := ⟨l.1.val,h.1⟩
    let b : Fin g := ⟨r.1.val-g,by omega⟩
    if l.2 = i.2 ∧ r.2 = i.2 ∧ G.Forms i.1 a b
      then some ((a,i.2),(b,i.2)) else none
  else none

def verified (G : Tripartite V g) (c : Inner g p → Option (Side g p × Side g p))
    (i : Inner g p) : Option (Inner g p × Inner g p) :=
  (c i).bind (fun z => G.check i z.1 z.2)

theorem check_iff {L R : Side g p} : G.check i L R = some (l,r) ↔
    L = abKey l ∧ R = bcKey r ∧ l.2 = i.2 ∧ r.2 = i.2 ∧ G.Forms i.1 l.1 r.1 := by
  constructor
  · unfold check
    split
    · rename_i h
      dsimp only
      split
      · rename_i k
        intro eq
        cases eq
        exact ⟨Prod.ext rfl k.1,Prod.ext (Fin.ext (by dsimp [bcKey]; omega)) k.2.1,rfl,rfl,k.2.2⟩
      · intro eq; contradiction
    · intro eq; contradiction
  · rintro ⟨rfl,rfl,hl,hr,tri⟩
    simp [check,abKey,bcKey,l.1.isLt,hl,hr,tri,Prod.ext_iff]

theorem verified_iff : G.verified c i = some (l,r) ↔
    c i = some (abKey l,bcKey r) ∧ l.2 = i.2 ∧ r.2 = i.2 ∧ G.Forms i.1 l.1 r.1 := by
  unfold verified
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨L,R⟩,raw,h⟩
    obtain ⟨rfl,rfl,rest⟩ := check_iff.mp h
    exact ⟨raw,rest⟩
  · rintro ⟨raw,rest⟩
    exact ⟨_,raw,check_iff.mpr ⟨rfl,rfl,rest⟩⟩

end Tripartite
end FccHP
