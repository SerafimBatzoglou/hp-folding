module
public import TriAPX.DemandTime

/-! Read the level via the clause users of each disk. Count earlier
disks of that same level to compute the exact local residue. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Patch Finset Formula

theorem rankColor {n : ℕ} (C : Coloring n) (x : Fin n) :
    C.rank x = (univ.filter fun y => C.level y = C.level x ∧ y < x).card := by
  have e (j : Fin C.t) (i : Fin (C.members j).card) :
      C.rankAt j (C.index j i) =
        (univ.filter fun y => C.level y = j ∧ y < C.index j i).card := by
    rw [C.rankIndex,← Fin.card_Iio]
    apply card_bij (fun a _ => C.index j a)
    · exact fun a h => mem_filter.mpr ⟨mem_univ _,C.owner _ _,C.increasing j (mem_Iio.mp h)⟩
    · exact fun _ _ _ _ h => (C.increasing j).injective h
    intro y hy
    obtain ⟨l,r⟩ := (mem_filter.mp hy).2
    obtain ⟨a,rfl⟩ := C.covers l
    exact ⟨a,mem_Iio.mpr ((C.increasing j).lt_iff_lt.mp r),rfl⟩
  obtain ⟨i,a⟩ := C.covers (i := x) rfl
  simpa only [a,Coloring.rank] using e (C.level x) i

variable {U R : Type} {k : U → R} {x : U → Tape} {t n : U → ℕ}

theorem paintTime {C : ∀ u, Coloring (n u)}
    (size : Count k x n) (period : Count k x (fun u => (C u).p))
    (l : Counts k x (fun u i => ((C u).level i).val))
    (d : ∀ u, Fin (n u)) (a : Count k x (fun u => (d u).val)) :
    Count k x (fun u => ((C u).paint (d u).val).val) := by
  have j := l.atIndex d a
  have r := Count.filter (fun u => Numbering.fin (n u))
    (fun u i => (C u).level i = (C u).level (d u) ∧ i < d u) size (by
      intro W f z i src idx
      have p := Check.eq (l W f z i src idx) (Pins.count_from j src)
      have q := Check.lt idx (Pins.count_from a src)
      exact (p.and q).bit fun _ => by
        simp only [decide_eq_true_eq,Fin.ext_iff,Fin.lt_def]
        rfl)
  have c := r.congr (fun u => (rankColor (C u) (d u)).symm)
  apply ((j.mul period).add (c.modulo period (fun u => (C u).pos))).succ.congr
  intro u
  rw [Coloring.paint,dite_eq_left (d u).isLt]
  rfl

theorem levelTime {A : U → Single} {l : ∀ u, Fin (A u).n → Fin (t u)}
    (h : Ready k x (fun u => (A u).F)) (p : Count k x t)
    (ok : ∀ u, (A u).F.Independent (l u))
    (c : Counts k x (fun u i => (l u i).val)) :
    Counts k x (fun u d => ((A u).F.diskLevel (A u).book.slot (l u) d).val) := by
  intro W f z d src idx
  have v := h.pull src
  apply Count.locate (fun w => Numbering.fin (t (f w)))
    (fun w => (A (f w)).F.diskLevel (A (f w)).book.slot (l (f w)) (d w)) (Pins.count_from p src)
  intro V g y j s a
  have e := v.pull s
  have q := Check.some (fun r => Numbering.fin (A (f (g r))).n)
    (fun r i => l (f (g r)) i = j r ∧ ∃ b, ((A (f (g r))).book.slot.symm
      ((A (f (g r))).F.demand i b)).val = (d (g r)).val) e.len (by
      intro L m u i b w
      have read := (((c.pull src).pull s).pull b).atIndex i w
      have ja := Pins.count_from a b
      have test := Check.eq read ja
      apply Check.and (test.iff fun _ => Fin.ext_iff.symm)
      apply Check.fixed
      intro r
      have addr := demandTime (A := fun z => A (f (g (m z)))) (e.pull b) i w r
      have old := Pins.count_from idx s
      have now := Pins.count_from old b
      exact Check.eq addr now)
  exact q.bit fun r => decide_eq_true_iff.trans
    (sameUser _ _ (ok (f (g r))) (d (g r)) (j r)).symm

end TriAPX.Program
