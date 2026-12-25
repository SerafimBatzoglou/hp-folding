module

public import FccHP.RouteFolds

/-! Simultaneous, exact-length exterior joins. The disjointness
statement includes both endpoints of each join. -/
@[expose] public section
namespace FccHP.Route
variable {k : ℕ} {i j : Fin k} {t : Fin k → Tip}
variable {B : ℤ} {p q : Fin k → Tip} {x : Site}

variable {a : ∀ i, Lead B true (p i)} {b : ∀ i, Lead B false (q i)}

def Bridge (a : ∀ i, Lead B true (p i)) (b : ∀ i, Lead B false (q i))
    (i : Fin k) (L : ℕ) (F : Fold (spacer (L+1))) :=
  (∀ t, t.val = 0 → F.pos t = cart (a i).tip) ∧
  (∀ t, t.val = L → F.pos t = cart (b i).tip) ∧
  ∀ t, ∃ x, corridor a b i x ∧ F.pos t = cart x

theorem Leads.spacers {bits P g : ℕ} (d : Leads B p q a b) (scale : B = size bits P g) :
    let L := Seven.spacing bits P g
    ∃ F : Fin k → Fold (spacer (L+1)), (∀ i, Bridge a b i L (F i)) ∧
      (∀ i j, i ≠ j → ∀ s t, (F i).pos s ≠ (F j).pos t) ∧
      ∀ i t x, Inside B x → (F i).pos t = cart x → sides a b i x := by
  let L := Seven.spacing bits P g
  have eq : (L : ℤ) = 100000*B := by rw [scale]; exact size_spacing bits P g
  have paths (i : Fin k) : ∃ F, Bridge a b i L F := by
    have c := d.connect i
    rw [← eq] at c
    obtain ⟨_,h⟩ := c
    exact h.realize
  choose F ok using paths
  refine ⟨F,ok,?_,?_⟩
  · intro i j ne s t same
    obtain ⟨x,m,e⟩ := (ok i).2.2 s
    obtain ⟨y,n,h⟩ := (ok j).2.2 t
    have sub := cart_inj (e.symm.trans (same.trans h))
    exact d.disjoint ne m (sub.symm ▸ n)
  · intro i t x loc eq
    obtain ⟨y,m,e⟩ := (ok i).2.2 t
    exact local_side _ _ ((cart_inj (e.symm.trans eq)) ▸ m) loc

end FccHP.Route
