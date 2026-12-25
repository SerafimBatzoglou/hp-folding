module

public import CubicHP.Threaded

/-! Straight lattice segments with both endpoints included. -/
@[expose] public section
namespace CubicHP.Build
open Letter
def segment (f : ℤ → Site) (lo hi : ℤ) : Piece :=
  List.ofFn fun i : Fin (hi-lo+1).toNat => (P,f (lo+i.val))

def Polar (p : Piece) (a b : Site) := Trace p (List.replicate p.length P) a b

theorem Polar.append {p q : Piece} {a b c d : Site}
    (h : Polar p a b) (k : Polar q c d) (e : Adj b c) : Polar (p ++ q) a d := by
  rw [Polar,List.length_append,List.replicate_add]
  exact Trace.append h k e

theorem Polar.rev {p : Piece} {a b : Site} (h : Polar p a b) : Polar p.reverse b a := by
  unfold Polar at h ⊢
  simpa only [List.reverse_replicate,List.length_reverse] using h.rev

theorem segment_length {f : ℤ → Site} {lo hi : ℤ} (h : lo ≤ hi) :
    ((segment f lo hi).length : ℤ) = hi-lo+1 := by
  rw [segment,List.length_ofFn,Int.toNat_of_nonneg (by omega)]

theorem segment_mem {f : ℤ → Site} {lo hi : ℤ} {a : Cell} (m : a ∈ segment f lo hi) :
    ∃ x, lo ≤ x ∧ x ≤ hi ∧ a.2 = f x := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
  exact ⟨_,by omega,by omega,rfl⟩

theorem segment_single {f : ℤ → Site} (inj : Function.Injective f) (lo hi : ℤ) :
    Single (segment f lo hi) := by
  rw [Single,segment,List.map_ofFn,List.nodup_ofFn]
  intro i j e
  have eq := inj (show f (lo+i.val) = f (lo+j.val) from e)
  exact Fin.ext (by omega)

theorem segment_polar {f : ℤ → Site} (unit : ∀ z, Adj (f z) (f (z+1)))
    {lo hi : ℤ} (ok : lo ≤ hi) :
    Polar (segment f lo hi) (f lo) (f hi) := by
  have pos : 0 < (hi-lo+1).toNat := by omega
  unfold segment Polar
  constructor
  · simp [List.map_ofFn,Function.comp_def,List.ofFn_const]
  · rw [List.map_ofFn,List.head?_eq_getElem?,List.getElem?_eq_getElem
      (by rwa [List.length_ofFn]),List.getElem_ofFn]
    simp
  · rw [List.map_ofFn,List.getLast?_eq_getElem?,List.getElem?_eq_getElem
      (by rw [List.length_ofFn]; omega),List.getElem_ofFn]
    simp only [Function.comp_apply,List.length_ofFn]
    rw [show lo+↑((hi-lo+1).toNat - 1) = hi by omega]
  · rw [List.map_ofFn,List.isChain_iff_getElem]
    intro i h
    simp only [List.getElem_ofFn,Function.comp_apply,Nat.cast_add,Nat.cast_one,← add_assoc]
    exact unit _

end CubicHP.Build
