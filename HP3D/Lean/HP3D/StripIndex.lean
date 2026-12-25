module

public import HP3D.StripPanel

/-! Compact row codes. Each eleven-bit digit selects an already certified edge. Even an invalid index falls back to a proved edge. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour

def pages := [tests0,tests64,tests128,tests192,tests256,
  tests320,tests384,tests448,tests512,tests576,
  tests640,tests704,tests768,tests832,tests896,
  tests960,tests1024,tests1088,tests1152,tests1216,
  tests1280]

theorem flat : pages.flatten = tests := by
  simp only [pages,tests,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]

def defaultArc : Arc := ⟨16,17,true,0,0,0,0⟩

theorem default_mem : defaultArc ∈ arcs := by
  apply List.mem_map.mpr
  refine ⟨(defaultArc,0),?_,rfl⟩
  rw [← flat]
  exact List.mem_flatten.mpr ⟨tests0,List.mem_cons_self, List.mem_cons_self⟩

def readArc (i : ℕ) : Arc :=
  match pages[i/64]? with
  | none => defaultArc
  | some s =>
    match s[i%64]? with
    | none => defaultArc
    | some p => p.1

theorem read_mem (i : ℕ) : readArc i ∈ arcs := by
  unfold readArc
  split
  · exact default_mem
  next s e =>
    split
    · exact default_mem
    next p h =>
      apply List.mem_map.mpr
      refine ⟨p,?_,rfl⟩
      rw [← flat]
      exact List.mem_flatten.mpr ⟨s,List.mem_of_getElem? e,List.mem_of_getElem? h⟩

def decode : ℕ → ℕ → List Arc
  | 0, _ => []
  | n+1, b => readArc (b%2048) :: decode n (b/2048)

theorem decode_mem (n b : ℕ) : decode n b ⊆ arcs := by
  induction n generalizing b with
  | zero => simp [decode]
  | succ n ih => exact List.cons_subset.mpr ⟨read_mem _,ih _⟩

theorem decode_length (n b : ℕ) : (decode n b).length = n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp [decode,ih]

def trial (p : Panel) (n b : ℕ) := p.check (draw (decode n b) p.finish)

theorem tested {p : Panel} {n b u : ℕ} {w : Gaps} (a : p.ok = true)
    (h : trial p n b = true) (g : Uses p.bank (decode n b) w u) (z : ℤ) :
    Section w p.x p.y z p.n (p.more z) (125*n) (p.price+2*u) := by
  have f := Panel.place a h (decode_mem n b) g z
  rwa [decode_length] at f

end Detour

end HP3D.Profile.Runs.Strip
