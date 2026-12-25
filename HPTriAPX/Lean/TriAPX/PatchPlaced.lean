module
public import TriAPX.PatchText

/-! Transport the six rows into a larger text. Label isolation for
the whole palette implies the three separate reservation properties. -/
@[expose] public section
namespace TriAPX.Patch.Schedule
variable {k : ℕ} {α : Type} {B : Triples α} {M : Schedule k}

structure Placed (M : Schedule k) (B : Triples α) where
  I : M.table.Insert B
  forward : I.rev = false
  only : ∀ z, 64 < B.tag z → B.tag z ≤ 88 → ∃ a, z = I.key a

namespace Placed
variable (U : M.Placed B)

def row (d : Fin 3) (v : Bool) := (M.insert d v).into U.I U.forward

theorem onlyRow (d : Fin 3) (z : α) (lo : base d < B.tag z) (hi : B.tag z ≤ base d+8) :
    ∃ i, z = (U.row d false).key i ∨ z = (U.row d true).key i := by
  unfold base at lo hi
  obtain ⟨⟨⟨c,i⟩,t⟩,rfl⟩ := U.only z (by omega) (by omega)
  rw [U.I.tag] at lo hi
  change _ < 64+8*c.val+i.val%8+1 at lo
  change 64+8*c.val+i.val%8+1 ≤ _ at hi
  have : c = d := Fin.ext (by omega)
  subst c
  refine ⟨i,?_⟩
  cases g : side d t with
  | false =>
    left
    change _ = U.I.key ((d,i),side d false)
    rw [←g,twice]
  | true =>
    right
    change _ = U.I.key ((d,i),side d true)
    rw [←g,twice]

variable [Fintype α]

theorem times (d : Fin 3) (v : Bool) :
    (U.row d v).lo.val = U.I.lo.val + M.start d v ∧
    (U.row d v).hi.val = U.I.lo.val + M.finish d v := by
  simp only [row,Triples.Insert.lo,Triples.Insert.hi,Triples.Insert.into,insert,finish]
  omega

theorem earlier {d c : Fin 3} {v t : Bool} (h : M.finish d v < M.start c t) :
    (U.row d v).hi.val < (U.row c t).lo.val := by
  rw [(U.times d v).2,(U.times c t).1]
  omega

def bank (d : Fin 3) : Bank B k d where
  early := U.row d false
  late := U.row d true
  first := rfl
  second := rfl
  before := U.earlier (M.before d)
  only := U.onlyRow d

def three : Three B k where
  A := U.bank 0
  B' := U.bank 1
  P := U.bank 2
  above := U.earlier (d := 2) (v := false) (c := 0) (t := false) M.over
  out := U.earlier (d := 0) (v := false) (c := 1) (t := false) M.out
  inside := U.earlier (d := 1) (v := false) (c := 0) (t := true) M.mid
  left := U.earlier (d := 0) (v := true) (c := 2) (t := true) M.west
  back := U.earlier (d := 2) (v := true) (c := 1) (t := true) M.back

end Placed
end TriAPX.Patch.Schedule
