module

public import CubicHP.CrossWalk

/-! Eight rails per tile, including the three idle strands. -/
@[expose] public section
namespace CubicHP.Build

def offsets : List Rail := [(0,0),(1,0),(-1,0),(0,1),(0,-1),(2,0),(1,1),(1,-1)]
def spares (b : Rail) : List Rail :=
  [(b.1+2,b.2),(b.1+1,b.2+1),(b.1+1,b.2-1)]
def tile (b : Rail) := offsets.map (b + ·)
def stamp (a : Rail) := (a.1%2,(a.1+a.2)%4)
def center (n : ℕ) (p : ℕ × ℕ) : Rail :=
  (3+2*((p.1 : ℤ)+p.2),2+2*(n : ℤ)+2*((p.1 : ℤ)-p.2))

theorem tile_split (b : Rail) : tile b = (leaves b).rails b ++ spares b := by
  rcases b with ⟨y,z⟩
  simp [tile,offsets,leaves,Crew.rails,Crew.arms,spares,Prod.mk_add_mk,sub_eq_add_neg]

theorem tile_distinct (b : Rail) : (tile b).Nodup :=
  (show offsets.Nodup by decide).map (add_right_injective b)

theorem stamp_inj : ∀ x ∈ offsets, ∀ y ∈ offsets, stamp x = stamp y → x = y := by decide

theorem tile_unique {n : ℕ} {p q : ℕ × ℕ} {a : Rail}
    (h : a ∈ tile (center n p)) (k : a ∈ tile (center n q)) : p = q := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp k
  have e := congrArg Prod.fst eq
  have f := congrArg Prod.snd eq
  simp only [center,Prod.fst_add,Prod.snd_add] at e f
  have s : stamp x = stamp y := by unfold stamp; apply Prod.ext <;> dsimp only <;> omega
  obtain rfl := stamp_inj x hx y hy s
  apply Prod.ext <;> omega

theorem offset_size : ∀ a ∈ offsets, -1 ≤ a.1 ∧ a.1 ≤ 2 ∧ -1 ≤ a.2 ∧ a.2 ≤ 1 := by decide

theorem tile_box {n : ℕ} {p : ℕ × ℕ} {a : Rail}
    (i : 1 ≤ p.1 ∧ p.1 ≤ n) (j : 1 ≤ p.2 ∧ p.2 ≤ n)
    (h : a ∈ tile (center n p)) :
    0 < a.1 ∧ a.1 ≤ 4*(n : ℤ)+5 ∧ 0 < a.2 ∧ a.2 ≤ 4*(n : ℤ)+3 := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  have := offset_size _ hx
  simp only [center,Prod.fst_add,Prod.snd_add]
  omega

end CubicHP.Build
