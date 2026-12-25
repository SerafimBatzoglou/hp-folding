module

public import SquareHP.Exterior
public import Mathlib.Order.Interval.Finset.Nat

/-! The face field of the interval i to j is supported on at most
    j+1-i sites, even when the fold wanders very far before that interval. -/
@[expose] public section
namespace SquareHP.Fold
open Flux
variable {w : Word} (f : Fold w) {i j : Idx w}

theorem paint_vanish (n : ℕ) : Vanish (f.paint n) := by
  induction n with
  | zero => exact ⟨0,fun z _ => by simp [paint]⟩
  | succ n ih =>
    have eq : f.paint (n+1) =
        fun z => f.paint n z + edge (f.atTime n) (f.atTime (n+1)) z := by
      ext z
      simp [paint, Finset.sum_range_succ]
    rw [eq]
    exact ih.combine (vanish_edge _ _) (· + ·) rfl

theorem vanish (i j : Idx w) : Vanish (f.winding i j) :=
  ((f.paint_vanish j.val).combine (f.paint_vanish i.val) (· - ·) rfl).combine
    (vanish_edge _ _) (· + ·) rfl

def rim (i j : Idx w) := (Finset.Icc i.val j.val).image f.atTime

theorem rim_size (i j : Idx w) : (f.rim i j).card ≤ j.val+1-i.val := by
  simpa only [rim,Nat.card_Icc] using
    (Finset.card_image_le (f := f.atTime) (s := Finset.Icc i.val j.val))

theorem winding_out (contact : j ∈ f.mates i) (ord : i.val < j.val)
    {x y : Site} (test : Adj x y) (out : x ∉ f.rim i j) :
    jump (f.winding i j) x y = 0 := by
  have miss (n : ℕ) (a : i.val ≤ n) (b : n ≤ j.val) : f.atTime n ≠ x :=
    fun e => out (Finset.mem_image.mpr ⟨n,Finset.mem_Icc.mpr ⟨a,b⟩,e⟩)
  have xi := miss i.val le_rfl ord.le
  have xj := miss j.val ord.le le_rfl
  rw [f.at_index] at xi xj
  have same : f.flow j.val x y = f.flow i.val x y := by
    have extra (n) (hn : n ∈ Finset.range (j.val-i.val)) :
        toll (f.atTime (i.val+n)) (f.atTime (i.val+n+1)) x y = 0 := by
      have := Finset.mem_range.mp hn
      have a := miss (i.val+n) (by omega) (by omega)
      have b := miss (i.val+n+1) (by omega) (by omega)
      simp [toll,a,b]
    have e := Finset.sum_range_add (fun n => toll (f.atTime n) (f.atTime (n+1)) x y)
      i.val (j.val-i.val)
    rw [Nat.add_sub_of_le ord.le,Finset.sum_eq_zero extra,add_zero] at e
    exact e
  rw [f.winding_jump contact test,same]
  simp [toll,xi,xj]

theorem supported (contact : j ∈ f.mates i) (ord : i.val < j.val) :
    Supported (f.winding i j) (f.rim i j) := by
  intro x y test ne
  constructor
  · exact by_contra fun out => ne (f.winding_out contact ord test out)
  · by_contra out
    have a := f.winding_out contact ord (adj_symm test) out
    rw [jump_symm,neg_eq_zero] at a
    exact ne a

theorem escape {F : Site → ℤ} {S : Finset Site} (v : Vanish F) (s : Supported F S)
    {a b : ℕ} (hb : b < w.length) (long : S.card^2 < b-a) :
    ∃ t, a ≤ t ∧ t < b ∧ f.lhs F t = 0 := by
  by_contra! bad
  have sub : (Finset.Ico a b).image f.atTime ⊆ envelope S := by
    intro x hx
    obtain ⟨t,m,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u,l⟩ := Finset.mem_Ico.mp m
    exact incident v s (f.step_time (by omega : t+1 < w.length)) (bad t u l)
  have inj : Set.InjOn f.atTime (↑(Finset.Ico a b)) := by
    intro t mt r mr eq
    have h := (Finset.mem_Ico.mp mt).2
    have g := (Finset.mem_Ico.mp mr).2
    exact (f.time_unique (by omega : t < w.length) (by omega : r < w.length)).mp eq
  have h := (Finset.card_le_card sub).trans (envelope_card S)
  rw [Finset.card_image_of_injOn inj,Nat.card_Ico] at h
  omega

end SquareHP.Fold
