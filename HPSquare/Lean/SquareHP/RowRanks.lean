module

public import SquareHP.RowCounts

/-! Bijection between all arm ranks and the hydrophobic sites of the word.
    This is an input-side statement. Contact partners may still be arbitrary. -/

@[expose] public section
namespace SquareHP.Rails.Size

variable {s : Size}

/-- Arm in word order, local rank in increasing column order. -/
structure Mark (s : Size) where
  arm : Fin 21
  loc : Fin (s.width (row arm.val))

namespace Mark
variable (p : Mark s)

def serial : Fin (s.width (row p.arm.val)) :=
  if p.arm.val < 11 then p.loc else p.loc.rev

def ofSerial (i : Fin 21) (j : Fin (s.width (row i.val))) : Mark s :=
  ⟨i, if i.val < 11 then j else j.rev⟩

theorem serial_ofSerial (i : Fin 21) (j : Fin (s.width (row i.val))) :
    (ofSerial i j).serial = j := by
  simp only [serial, ofSerial]
  split <;> simp

theorem ofSerial_serial : ofSerial p.arm p.serial = p := by
  cases p with
  | mk i j =>
    simp only [ofSerial,serial]
    split <;> simp

def index : Fin (s.firstH+s.secondH) :=
  ⟨s.start p.arm.val + p.serial.val, by
    have h := s.start_mono (show p.arm.val+1 ≤ 21 from p.arm.isLt)
    rw [s.all_count,s.start_succ] at h
    have := p.serial.isLt
    omega⟩

theorem between :
    s.start p.arm.val ≤ p.index.val ∧ p.index.val < s.start (p.arm.val+1) := by
  rw [s.start_succ]
  have := p.serial.isLt
  simp only [index]
  omega

theorem arm_order {p q : Mark s} (h : p.arm.val < q.arm.val) : p.index < q.index :=
  Nat.lt_of_lt_of_le p.between.2 ((s.start_mono h).trans q.between.1)

theorem index_inj : Function.Injective (@index s) := by
  intro p q eq
  have u : p.arm = q.arm := by
    rcases lt_trichotomy p.arm.val q.arm.val with h|h|h
    · exact False.elim ((arm_order h).ne eq)
    · exact Fin.ext h
    · exact False.elim ((arm_order h).ne eq.symm)
  cases p with
  | mk i x =>
    cases q with
    | mk j y =>
      change i = j at u
      subst j
      have h := congrArg Fin.val eq
      simp only [index, Nat.add_right_inj] at h
      have e := Fin.ext h
      exact (ofSerial_serial (s := s) ⟨i,x⟩).symm.trans
        ((congrArg (@ofSerial s i) e).trans (ofSerial_serial (s := s) ⟨i,y⟩))

theorem locate {i t : ℕ} (lt : i < s.start t) :
    ∃ j, j < t ∧ s.start j ≤ i ∧ i < s.start (j+1) := by
  induction t with
  | zero => rw [s.start_zero] at lt; omega
  | succ t ih =>
    by_cases h : i < s.start t
    · obtain ⟨j,a,b,c⟩ := ih h
      exact ⟨j,by omega,b,c⟩
    · exact ⟨t,by omega,by omega,lt⟩

theorem index_surj : Function.Surjective (@index s) := by
  intro r
  have h : r.val < s.start 21 := by rw [s.all_count]; exact r.isLt
  obtain ⟨j,b,l,u⟩ := locate h
  rw [s.start_succ] at u
  let i : Fin 21 := ⟨j,b⟩
  let t : Fin (s.width (row i.val)) := ⟨r.val - s.start j, by change _ < s.width (row j); omega⟩
  refine ⟨ofSerial i t,Fin.ext ?_⟩
  change s.start j + (ofSerial i t).serial.val = r.val
  rw [serial_ofSerial]
  exact Nat.add_sub_of_le l

theorem first_iff : p.index.val < s.firstH ↔ p.arm.val < 11 := by
  conv => lhs; rhs; rw [← s.split_count]
  constructor
  · intro e
    exact lt_of_not_ge fun h => (not_le.mpr e) ((s.start_mono h).trans p.between.1)
  · intro h
    exact lt_of_lt_of_le p.between.2 (s.start_mono h)

theorem serial_order (i : Fin 21) (x y : Fin (s.width (row i.val))) :
    (Mark.mk i x : Mark s).index < (Mark.mk i y : Mark s).index ↔
      if i.val < 11 then x < y else y < x := by
  simp only [index, Fin.lt_def, serial]
  split
  · omega
  · simp only [Fin.val_rev]
    omega

def site (tape : s.Tape) (p : Mark s) : HPos tape.word :=
  ⟨tape.rank p.index, tape.marked _⟩

theorem site_bijective (tape : s.Tape) : Function.Bijective (site tape) := by
  constructor
  · intro p q e
    exact index_inj (tape.injective (congrArg Subtype.val e))
  · intro i
    obtain ⟨r,e⟩ := (tape.letters i.val).mp i.property
    obtain ⟨q,rfl⟩ := index_surj r
    exact ⟨q,Subtype.ext e⟩

theorem side_iff (tape : s.Tape) : (site tape p).val ∈ side tape.word tape.firstColor ↔
    p.arm.val < 11 := by
  rw [mem_side, and_iff_right (site tape p).property]
  exact (tape.color_iff s.positive.1 p.index).trans p.first_iff

theorem across (tape : s.Tape) (f : Fold tape.word) {p q : Mark s}
    (adj : f.graph.Adj (site tape p) (site tape q)) :
    (p.arm.val < 11 ↔ 11 ≤ q.arm.val) := by
  have a : (site tape q).val ∈ f.mates (site tape p).val := adj
  have b := f.mate_symm (site tape p).property a
  constructor
  · intro e
    have d := f.mate_flip ((p.side_iff tape).mpr e) a
    exact le_of_not_gt fun h => Finset.disjoint_left.mp (disjoint_side _ _)
      ((q.side_iff tape).mpr h) d
  · intro e
    have d : (site tape q).val ∈ side tape.word (!tape.firstColor) := by
      have h : (site tape q).val ∈ side tape.word tape.firstColor ∪
          side tape.word (!tape.firstColor) := by
        rw [split_side]
        exact (site tape q).property
      exact (Finset.mem_union.mp h).resolve_left fun j => not_lt.mpr e ((q.side_iff tape).mp j)
    have r := f.mate_flip d b
    rw [Bool.not_not] at r
    exact (p.side_iff tape).mp r

end Mark
end SquareHP.Rails.Size
