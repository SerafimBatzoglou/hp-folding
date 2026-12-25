module

public import HP3D.Encoding
public import HP3D.FiniteControl
public import Mathlib.Data.Fintype.Prod

/-! An independent formulation in terms of positions, Euclidean distance, unordered
contact pairs and the actual halt tape. No search or certificate definitions enter it. -/
@[expose] public section
namespace HP3D.Paper
open FccHP FccHP.Letter NPComplete.CookLevin

def squared (d : Site) : ℤ := d.1*d.1 + d.2.1*d.2.1 + d.2.2*d.2.2

def Walk {n : ℕ} (x : Fin n → Site) : Prop :=
  Function.Injective x ∧
  (∀ i, ((x i).1 + (x i).2.1 + (x i).2.2) % 2 = 0) ∧
  ∀ i j, i.val + 1 = j.val → squared (x j - x i) = 2

def contacts (w : Word) (x : Fin w.length → Site) : Finset (Fin w.length × Fin w.length) :=
  Finset.univ.filter fun (i,j) =>
    w.get i = H ∧ w.get j = H ∧ i.val + 1 < j.val ∧ squared (x j - x i) = 2

def bits {n : ℕ} (x : Fin n → Site) : List Bool :=
  (List.ofFn fun i : Fin (n-1) =>
    x ⟨i.val+1, by omega⟩ - x ⟨i.val, by omega⟩).flatMap encode

/-- One machine and one polynomial for all inputs. Only the output is anchored. -/
def Statement : Prop :=
  ∃ (Q : Type) (_finite : Fintype Q) (_start : Inhabited Q)
    (machine : Turing.TM0.Machine (Option Bool) Q) (time : Polynomial ℕ),
    ∀ w : Word, ∃ x : Fin w.length → Site,
      Walk x ∧ (∀ i, i.val = 0 → x i = 0) ∧
      MachineOutputsInTime machine (w.map fun c => some (decide (c = H)))
        ((bits x).map some) (time.eval w.length) ∧
      ∀ y : Fin w.length → Site, Walk y →
        3 * (contacts w y).card ≤ 4 * (contacts w x).card

private theorem nonneg (x : ℤ) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · rw [← Int.neg_mul_neg]
    exact Int.mul_nonneg (by omega) (by omega)

private def small : Finset ℤ := {-1, 0, 1}

private theorem bound (x : ℤ) (h : x*x ≤ 2) : x ∈ small := by
  have large (z : ℤ) (hz : 2 ≤ z) : 4 ≤ z*z :=
    Int.mul_le_mul hz hz (by decide) (by omega)
  have a : x < 2 := by
    by_contra! hj
    have := large x hj
    omega
  have b : -x < 2 := by
    by_contra! hj
    have := large (-x) hj
    rw [Int.neg_mul_neg] at this
    omega
  simp only [small, Finset.mem_insert, Finset.mem_singleton]
  omega

private def box : Finset Site := small ×ˢ small ×ˢ small

private theorem inside (d : Site) (h : squared d ≤ 2) : d ∈ box := by
  have h₀ := nonneg d.1
  have h₁ := nonneg d.2.1
  have h₂ := nonneg d.2.2
  unfold squared at h
  exact Finset.mem_product.mpr ⟨bound _ (by omega),
    Finset.mem_product.mpr ⟨bound _ (by omega), bound _ (by omega)⟩⟩

theorem direction (d : Site) : d ∈ dirs ↔ squared d = 2 := by
  constructor
  · exact (show ∀ v ∈ dirs, squared v = 2 by decide +kernel) d
  · intro h
    exact (show ∀ v ∈ box, squared v = 2 → v ∈ dirs by decide +kernel) d
      (inside d h.le) h

theorem least_distance {x y : Site} (hx : OnFCC x) (hy : OnFCC y) (h : y ≠ x) :
    2 ≤ squared (y - x) := by
  have ne : y - x ≠ 0 := sub_ne_zero.mpr h
  have par : OnFCC (y-x) := by
    unfold OnFCC at *
    change (y.1 - x.1 + (y.2.1 - x.2.1) + (y.2.2 - x.2.2)) % 2 = 0
    omega
  by_cases b : squared (y - x) ≤ 2
  · exact (show ∀ v ∈ box, OnFCC v → v ≠ 0 → 2 ≤ squared v by decide +kernel)
      (y-x) (inside _ b) par ne
  omega

variable {w : Word}

theorem walk (f : Fold w) : Walk f.pos :=
  ⟨f.unique,f.lattice,fun i j h => (direction _).mp (f.step i j h)⟩

def fold (x : Fin w.length → Site) (h : Walk x) : Fold w :=
  ⟨x,h.2.1,h.1,fun i j a => (direction _).mpr (h.2.2 i j a)⟩

theorem count (f : Fold w) : (contacts w f.pos).card = f.score := by
  have eq : contacts w f.pos = ((hs w) ×ˢ (hs w)).filter
      (fun ij => ij.1.val + 1 < ij.2.val ∧ Adj (f.pos ij.1) (f.pos ij.2)) := by
    ext ⟨i,j⟩
    simp only [contacts,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_product,
      mem_hs,Adj,direction,and_assoc]
  rw [eq, Finset.card_filter, Finset.sum_product]
  simp only [Fold.score, Finset.card_filter]

def centered (f : Fold w) : Fold w where
  pos i := f.pos i - f.pos ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  lattice i := by
    let o : Idx w := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
    have a := f.lattice i
    have b := f.lattice o
    unfold OnFCC at *
    change ((f.pos i).1 - (f.pos o).1 + ((f.pos i).2.1 - (f.pos o).2.1) +
      ((f.pos i).2.2 - (f.pos o).2.2)) % 2 = 0
    omega
  unique := by
    intro i j h
    exact f.unique (sub_left_inj.mp h)
  step i j a := by
    unfold Adj
    rw [sub_sub_sub_cancel_right]
    exact f.step i j a

theorem origin (f : Fold w) (i : Idx w) (h : i.val = 0) : (centered f).pos i = 0 :=
  sub_eq_zero.mpr (congrArg f.pos (Fin.ext h))

theorem same_bits (f : Fold w) : bits (centered f).pos = output f := by
  simp only [bits,centered,output,moves,sub_sub_sub_cancel_right]

theorem length {n : ℕ} (x : Fin n → Site) : (bits x).length = 4 * (n-1) := by
  rw [bits,encode_length,List.length_ofFn]

theorem unique_positions {x y : Fin w.length → Site} (hx : Walk x) (hy : Walk y)
    (ax : ∀ i, i.val = 0 → x i = 0) (ay : ∀ i, i.val = 0 → y i = 0)
    (h : bits x = bits y) : x = y := by
  funext i
  let o : Fin w.length := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  have rel : x i - x o = y i - y o :=
    output_relative (f:=fold (w:=w) x hx) (g:=fold (w:=w) y hy) h i
  rwa [ax o rfl,ay o rfl,sub_zero,sub_zero] at rel

theorem input_symbols (w : Word) :
    tapeSymbols (letters w) = w.map fun c => some (decide (c = H)) := by
  simp only [tapeSymbols, letters, List.map_map, Function.comp_def]

theorem statement_iff : Statement ↔ ThreeQuarters := by
  constructor
  · rintro ⟨Q,fin,start,machine,p,h⟩
    choose x ok using h
    let f (w : Word) := fold (w:=w) (x w) (ok w).1
    refine ⟨f,⟨⟨Control.bundle machine,p,?_⟩⟩,?_⟩
    · intro w
      rw [letters_length,input_symbols]
      exact (ok w).2.2.1
    intro w g
    rw [← count g,← count (f w)]
    exact (ok w).2.2.2 g.pos (walk g)
  rintro ⟨f,⟨machine⟩,h⟩
  let m := machine.toTM0ComputableAux
  refine ⟨Control.State m,inferInstance,Control.initial m,Control.finite m,machine.time,?_⟩
  intro w
  refine ⟨(centered (f w)).pos,walk _,origin _,?_,?_⟩
  · have run := machine.outputsFun w
    rw [letters_length,input_symbols] at run
    rw [same_bits]
    exact Control.halt m run
  intro y hy
  let g := fold (w:=w) y hy
  change 3 * (contacts w g.pos).card ≤ _
  have eq : output (centered (f w)) = output (f w) := same_bits _
  rw [count,count,output_score eq]
  exact h w g

end HP3D.Paper
