module
public import TriAPX.IntegerTime

/-! Count active variables from the serialized list, including when
some addresses, or all addresses, are unused. -/
@[expose] public section
namespace TriAPX.Program.Ready
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Finset
variable {U V R : Type} {k : U → R} {x : U → Tape} {v n : U → ℕ}
  {F : ∀ u, Formula (v u) (n u)}

theorem pull (h : Ready k x F) {f : V → U} {z : V → Tape}
    (src : Fast (fun w => k (f w)) z (fun w => x (f w))) :
    Ready (fun w => k (f w)) z (fun w => F (f w)) := src.trans (Fast.pull h f)

theorem active (h : Ready k x F) {j : ∀ u, Fin (v u)}
    (idx : Count k x (fun u => (j u).val)) :
    Check k x (fun u => j u ∈ (F u).live) := by
  apply Check.iff (p := fun u => ∃ i, j u ∈ (F u i).vars) _ (fun u => by simp [Formula.live])
  apply Check.some (fun u => Numbering.fin (n u)) _ h.len
  intro W f z i src a
  have t := (h.pull src).get i a
  have p := Pins.count_from idx src
  have first : Count _ _ (fun w => (F (f w) (i w)).first.index.val) := t.first.first
  have second : Count _ _ (fun w => (F (f w) (i w)).second.index.val) := t.second.first.first
  have third : Count _ _ (fun w => (F (f w) (i w)).third.index.val) := t.second.second.first
  apply ((Check.eq p first).or ((Check.eq p second).or (Check.eq p third))).iff
  intro w
  simp only [Clause.vars,mem_insert,mem_singleton,Fin.ext_iff]

theorem live (h : Ready k x F) : Count k x (fun u => (F u).live.card) := by
  have c := Count.filter (fun u => Numbering.fin (v u)) (fun u j => j ∈ (F u).live)
    h.vars (fun _ _ _ j src idx => ((h.pull src).active (j := j) idx).run)
  exact c.congr fun _ => by simp

theorem columns (h : Ready k x F) :
    Count k x (fun u => Fintype.card (F u).ColumnId) :=
  ((Count.const k x 3).mul (h.live.add ((Count.const k x 46).mul h.len))).congr
    fun u => (F u).column_count.symm

theorem disks (h : Ready k x F) :
    Count k x (fun u => Fintype.card (F u).DiskId) :=
  (h.columns.add ((Count.const k x 95).mul h.len)).congr fun u => (F u).disk_count.symm

end TriAPX.Program.Ready
