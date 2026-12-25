module

public import FccHP.ReadTips

/-! The absolute center indices strictly increase during a scan.
This lets us identify each of the three passes by its list position. -/
@[expose] public section
namespace FccHP
open Alphabet
variable {w : Word} {q k M o n m : ℕ} {L : Alphabet q k M}
  {i j : Idx w} {a t : Tag q} {xs ys : List (Tag q)} {v : ℕ × ℕ}

def Earlier (a b : ℕ × ℕ) := a.1 < b.1

theorem Enclosed.ordered_ports (h : Enclosed w o (L.strand xs)) (t : Tag q) :
    (L.ports t o xs).Pairwise Earlier := by
  induction xs generalizing o with
  | nil => exact List.Pairwise.nil
  | cons a xs ih =>
    have before (n : ℕ) (v : ℕ × ℕ)
        (m : v ∈ L.ports t (o+(L.visit a).length) xs) :
        Earlier (o+2*L.half a.flip,n) v := by
      obtain ⟨x,eq,lo,_⟩ := h.tail.ports.mp m
      unfold Earlier
      rw [← eq]
      exact h.at_head.mid_between.2.trans_le lo
    have rest := ih h.tail
    rw [Alphabet.ports,Alphabet.visitSize_eq]
    split
    · exact List.pairwise_cons.mpr ⟨before _,rest⟩
    split
    · exact List.pairwise_cons.mpr ⟨before _,rest⟩
    exact rest

theorem Enclosed.ports_eq (h : Enclosed w o (L.strand xs))
    {vs : List (ℕ × ℕ)} (ordered : vs.Pairwise Earlier)
    (complete : ∀ v, Hit L t w o (o+(L.strand xs).length) v ↔ v ∈ vs) :
    L.ports t o xs = vs := by
  have nd {us : List (ℕ × ℕ)} (r : us.Pairwise Earlier) : us.Nodup :=
    r.imp (fun a e => by subst_vars; exact Nat.lt_irrefl _ a)
  have sorted := h.ordered_ports t
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ a b => False.elim (Nat.lt_asymm a b))
    sorted ordered ((List.perm_ext_iff_of_nodup (nd sorted) (nd ordered)).mpr
      (fun v => h.ports.trans (complete v)))

end FccHP
