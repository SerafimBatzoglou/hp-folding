module

public import CubicHP.Assemble

/-! Canonical arrangements are lists of parallel straight rails.
    Tracking the permutation of labeled cells also preserves all
    hydrophobic occupancies when certifying the score. -/
@[expose] public section
namespace CubicHP.Build

def rows (rs : List Rail) (x : ℤ) (w : Word) := rs.flatMap fun a => bar x a w

def Single (p : Piece) := (p.map Prod.snd).Nodup

variable {p q : Piece} {rs : List Rail} {x y : ℤ} {w : Word} {l : Letter} {a : Rail}

theorem Single.perm (h : Single p) (e : p.Perm q) : Single q :=
  (e.map Prod.snd).nodup_iff.mp h

theorem Single.join (h : Single p) (k : Single q)
    (sep : ∀ i ∈ p, ∀ j ∈ q, i.2 ≠ j.2) : Single (p ++ q) := by
  rw [Single,List.map_append,List.nodup_append]
  refine ⟨h,k,?_⟩
  intro a ha b hb
  obtain ⟨i,m,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,n,rfl⟩ := List.mem_map.mp hb
  exact sep _ m _ n

theorem in_rows (h : (l,y,a) ∈ rows rs x w) :
    a ∈ rs ∧ x ≤ y ∧ y < x+w.length := by
  obtain ⟨b,m,k⟩ := List.mem_flatMap.mp h
  obtain ⟨rfl,lo,hi⟩ := bar_member k
  exact ⟨m,lo,hi⟩

theorem rows_single (x : ℤ) (w : Word) (h : rs.Nodup) : Single (rows rs x w) := by
  induction rs with
  | nil => exact List.nodup_nil
  | cons a rs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp h
    rw [rows,List.flatMap_cons]
    refine Single.join (bar_unique x a w) (ih tail) ?_
    rintro ⟨l,y,b⟩ left ⟨k,z,c⟩ right eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have := (in_rows (rs := rs) right).1
    exact fresh ((bar_member left).1 ▸ this)

end CubicHP.Build
