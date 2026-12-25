module

public import SquareHP.Dual

/-! Local accounting for the two sides of an oriented walk through a vertex.
    The directions u and v point from that vertex to its predecessor and
    successor, respectively. -/
@[expose] public section
namespace SquareHP.Flux

def ccw (u : Site) : Site := (-u.2, u.1)

/-- The free directions strictly counterclockwise from v to u. -/
def sector (v u : Site) : Finset Site :=
  if u = ccw v then ∅ else if u = -v then {ccw v} else {ccw v,-v}

theorem ccw_dir {u : Site} (hu : u ∈ dirs) : ccw u ∈ dirs :=
  (show ∀ t ∈ dirs, ccw t ∈ dirs by decide +kernel) u hu

theorem sector_subset {v u d : Site} (hv : v ∈ dirs) (hu : u ∈ dirs)
    (ne : v ≠ u) (h : d ∈ sector v u) : d ∈ dirs ∧ d ≠ v ∧ d ≠ u :=
  (show ∀ a ∈ dirs, ∀ b ∈ dirs, a ≠ b →
    ∀ c ∈ sector a b, c ∈ dirs ∧ c ≠ a ∧ c ≠ b by decide +kernel) v hv u hu ne d h

theorem sector_partition {v u d : Site} (hv : v ∈ dirs) (hu : u ∈ dirs)
    (hd : d ∈ dirs) (ne : v ≠ u) (dv : d ≠ v) (du : d ≠ u) :
    d ∈ sector u v ↔ d ∉ sector v u :=
  (show ∀ a ∈ dirs, ∀ b ∈ dirs, ∀ c ∈ dirs, a ≠ b → c ≠ a → c ≠ b →
    (c ∈ sector b a ↔ c ∉ sector a b) by decide +kernel) v hv u hu d hd ne dv du

theorem different_sides {v u d e : Site} (hv : v ∈ dirs) (hu : u ∈ dirs)
    (hd : d ∈ dirs) (he : e ∈ dirs) (ne : v ≠ u) (dv : d ≠ v) (du : d ≠ u)
    (ev : e ≠ v) (eu : e ≠ u) (de : d ≠ e) :
    (d ∈ sector v u ↔ e ∉ sector v u) ↔ d = -e :=
  (show ∀ a ∈ dirs, ∀ b ∈ dirs, ∀ c ∈ dirs, ∀ t ∈ dirs,
    a ≠ b → c ≠ a → c ≠ b → t ≠ a → t ≠ b → c ≠ t →
    ((c ∈ sector a b ↔ t ∉ sector a b) ↔ c = -t) by decide +kernel)
    v hv u hu d hd e he ne dv du ev eu de

theorem corner (p : Site) {v : Site} (hv : v ∈ dirs) :
    left p (p+v) = left (p+ccw v) p := by
  simp only [dirs, Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl <;>
    ext <;> simp [left, ccw, south, west] <;> omega

theorem twice (u : Site) : ccw (ccw u) = -u := by
  ext <;> simp [ccw]

theorem sector_sum (F : Site → ℤ) (p : Site) {v u : Site}
    (hv : v ∈ dirs) (hu : u ∈ dirs) (ne : v ≠ u) :
    ∑ d ∈ sector v u, jump F p (p+d) = F (left (p+u) p) - F (left p (p+v)) := by
  have h := corner p hv
  have k := corner p (ccw_dir hv)
  rw [twice] at k
  have cases := (show ∀ a ∈ dirs, ∀ b ∈ dirs, a ≠ b →
    b = ccw a ∨ b = -a ∨ b = ccw (-a) by decide +kernel) v hv u hu ne
  have diff := (show ∀ a ∈ dirs, ccw a ≠ -a by decide +kernel) v hv
  unfold sector
  split
  next e => rw [e,←h,Finset.sum_empty,sub_self]
  next e =>
    split
    next t => rw [t, Finset.sum_singleton, jump, ←h,k]
    next t =>
      have r := (cases.resolve_left e).resolve_left t
      rw [Finset.sum_pair diff, jump,jump, ←h,k,r,←corner p (dir_neg hv)]
      omega

theorem sector_value (F : Site → ℤ) (p : Site) {v u d : Site}
    (hv : v ∈ dirs) (hd : d ∈ sector v u)
    (quiet : ∀ c ∈ sector v u, jump F p (p+c) = 0) :
    F (left p (p+v)) = F (left p (p+d)) := by
  have n : ccw v ∈ sector v u := by
    unfold sector at hd ⊢
    split_ifs at * <;> simp_all
  have e := sub_eq_zero.mp (quiet _ n)
  rw [corner p hv, ← e]
  have cases : d = ccw v ∨ d = -v := by
    unfold sector at hd
    split_ifs at hd <;> simp_all
  rcases cases with rfl|rfl
  · rfl
  · have k := corner p (ccw_dir hv)
    rw [twice] at k
    rw [k,sub_eq_zero.mp (quiet _ hd)]

end SquareHP.Flux
