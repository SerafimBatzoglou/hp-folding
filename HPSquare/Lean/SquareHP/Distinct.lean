module

public import SquareHP.Cluster

/-! Distinct cells within and between retained groups are disjoint.
    There is no requirement that any intervening group be retained. -/
@[expose] public section
namespace SquareHP.Rails.Size

namespace Program
variable {s : Size} (B : s.Program) (f : Fold B.schedule.tape.word)
  (low : 672*(s.ceiling-f.score) < s.mobile) {l : ℕ} (h : Block l)
  {i m : ℕ}

theorem split_cells (a b : Signs) (u : i+1 < (B.centers f l).card)
    (v : m+1 < (B.centers f l).card) (ne : i = m → a.2 ≠ b.2) :
    Disjoint (B.localCell f low h u (Plan.activeOff a)).region
      (B.localCell f low h v (Plan.activeOff b)).region := by
  rcases lt_trichotomy i m with lt|eq|lt
  · exact B.interval_disjoint f low h u v _ _ lt
  · have diff := ne eq
    rcases a with ⟨a,_|_⟩ <;> rcases b with ⟨b,_|_⟩ <;> try exact False.elim (diff rfl)
    · exact B.halves_disjoint f low h u v
    · exact (B.halves_disjoint f low h v u).symm
  · exact (B.interval_disjoint f low h v u _ _ lt).symm

end Program

namespace Plan.Cluster
variable {P : Plan} {f : Fold P.word} {low : 672*(P.size.ceiling-f.score) < P.size.mobile}
  {l r j k : ℕ} {h : Program.Block l} {g : Program.Block r} (C : P.Cluster f low h j)

theorem in_list (E : P.Cluster f low h k) (a b : Signs)
    (ne : j = k → a ≠ b) : Disjoint (C.cell a).region (E.cell b).region := by
  apply P.program.split_cells f low h a b
  intro eq same
  have x := (C.trigger a).held
  rw [eq] at x
  have y := C.kept.isolate (activePos j a) x (E.trigger b).held
  obtain ⟨u,v⟩ := activeRecover y.symm same
  exact ne u v

theorem pair (a b : Signs) (ne : a ≠ b) :
    Disjoint (C.cell a).region (C.cell b).region := C.in_list C a b (fun _ => ne)

theorem distinct (E : P.Cluster f low g k) (ne : l = r → j ≠ k) :
    Disjoint C.region E.region := by
  apply Set.disjoint_left.mpr
  intro p t w
  obtain ⟨a,x⟩ := Set.mem_iUnion.mp t
  obtain ⟨b,y⟩ := Set.mem_iUnion.mp w
  have dis : Disjoint (C.cell a).region (E.cell b).region := by
    rcases lt_trichotomy l r with lt|eq|lt
    · exact P.program.lists_disjoint f low h g lt (C.trigger a).held.1
        (E.trigger b).held.1 (activeOff a) (activeOff b)
    · subst r
      exact C.in_list E a b (fun v => False.elim (ne rfl v))
    · exact (P.program.lists_disjoint f low g h lt (E.trigger b).held.1
        (C.trigger a).held.1 (activeOff b) (activeOff a)).symm
  exact Set.disjoint_left.mp dis x y

end Plan.Cluster
end SquareHP.Rails.Size
