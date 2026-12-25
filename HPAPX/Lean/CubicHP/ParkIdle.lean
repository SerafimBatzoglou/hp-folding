module

public import CubicHP.ParkCross

/-! The three spare rails of every tile are straight idle strands,
    also on a tile whose central cross is unused. -/
@[expose] public section
namespace CubicHP.Build

def idleGroup {g : ℕ} (M w : ℕ) (e : Fin g) :=
  (spares (base e)).map fun a => linePart (idle M w) a

theorem idle_sources {g : ℕ} (M w : ℕ) (e : Fin g) :
    (idleGroup M w e).map Placed.source = List.replicate 3 (idle M w) := rfl

theorem idle_contents {g : ℕ} (M w : ℕ) (e : Fin g) :
    contents (idleGroup M w e) = rows (spares (base e)) 0 (core (idle M w).gates) := rfl

theorem park_idle {g : ℕ} (M w : ℕ) (e : Fin g) :
    Parked g (K w*M) {a | a ∈ spares (base e)} (idleGroup M w e) := by
  have h := tile_distinct (base e)
  rw [tile_split,List.nodup_append] at h
  have block := park_many (g := g) (m := K w*M) (spares (base e)) (fun a => {a})
    (fun a => [linePart (idle M w) a])
    (fun a ha => park_bar (idle_rated M w) (spare_color ha)
      (base_bound (e := e) (by rw [tile_split]; exact List.mem_append_right _ ha))
      (idle_even M w)) (fun a _ b _ ne => by simpa using ne) h.2.1
  apply block.mono
  rintro a ⟨b,m,hb⟩
  exact (show a = b from hb).symm ▸ m

end CubicHP.Build
