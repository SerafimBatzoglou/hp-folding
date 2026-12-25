module

public import FccHP.GraphRowExpand

/-! A polynomial-time raw transducer expands each sixteen-bit predicate mask into four truth tables. -/
@[expose] public section
namespace FccHP.GraphRow
open Iterate GraphTape Series Scan NPComplete.CookLevin
open Format (Data Field unary rows finite)
variable {N v m n t : ℕ} {S : Type} {C : Context S} {k b : ℕ}

variable {j : S → ℕ} {p : S → Val}

theorem gate (i : Num C 5 j) (v : Num C 0 (fun s => (p s).val)) :
    Num C 12 (fun s => (bitAt (C.a s) (j s) (p s)).toNat) := by
  have h := Net.table (j := p) (fun x => (ix x).val) v
  have z := (const C 16).mul (i.divConst (show 0 < 4 by decide))
  have b := ((z.add h).read true).eq (const C 1)
  let q := fun s => Fin.ofNat 4 (j s)
  have r : Num C 9 (fun s => (q s).val) := i.modConst (by decide : 0 < 4)
  have g (l : Bool) := Net.lookup (j := q)
    (fun a s => (testBit a (p s) l).toNat) r (fun a =>
      Net.table (j := p) (fun c => (testBit a c l).toNat) v)
  refine (b.choose (g true) (g false)).congr ?_
  intro s
  simp only [bitAt,Scan.cell,↓reduceIte,q]
  cases ((C.a s)[16*(j s/4)+(ix (p s)).val]?).getD false <;> rfl

theorem machineExpand : Nonempty (TM0ComputableInPolyTime id id expand) := by
  let M := fun s => (home.a s).length / 4
  let P := fun _ : Index M => Materialize.pairs.size
  have w := gate (p := fun s : Index P => s.2)
    (((index home M).lift P).widen (by decide : _ ≤ 5)) (index (home.child M) P)
  have v := Series.one (g := fun s : Index P => bitAt (home.a s.1.1) s.1.2.val s.2) w
  have h := Series.Word.each (const (home.child M) Materialize.pairs.size) v (by decide)
  have u := Series.Word.each ((lengths home).2.divConst (by decide : 0 < 4)) h (by decide)
  obtain ⟨a⟩ := Series.compile (F := fun x => expand x.2) u (by decide) (by decide)
  exact ⟨a.unary⟩
end FccHP.GraphRow
