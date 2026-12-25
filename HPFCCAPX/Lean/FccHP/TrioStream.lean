module

public import FccHP.TrioPacket
public import FccHP.EndpointCode

/-! Three graph edges of one triangle realize all occupied even
visits across the entire stream. Each idle strand covers an odd lane. -/
@[expose] public section
namespace FccHP.Stack
open Route Seven Alphabet
variable {bits : ℕ} {pos : 0 < bits}
  {p d s t n e : ℕ} {u v a b c z : ℤ} {xs ys : List (Tag (period bits))}

theorem idle_line (pos : 0 < bits) (u v : ℤ) (hp : 0 < p) :
    Run pos u 1 0 (origin bits p) v v (Family.idleList pos p) (lane v) := by
  induction p with
  | zero => omega
  | succ p ih =>
    have last := run_forward pos u v p 1 0 (by omega : 0 < 108*bits)
    rw [Nat.add_zero] at last
    rw [Family.idleList,stream,List.ofFn_succ',List.concat_eq_append,List.flatten_append,List.flatten_singleton,
      origin,Nat.mul_succ]
    by_cases eq : p = 0
    · subst p
      simpa [idle,origin] using last
    exact ((ih (by omega)).append last).change (by intro j _ _ z; simp [merge])

theorem trio_stream (pos : 0 < bits) (u v : ℤ) (hp : 0 < p) (A B C : Fin p → Bits bits) :
    Trio pos u v 0 (origin bits p)
      (stream fun j => packet pos (fun i => abRole (A j i) (B j i)))
      (stream fun j => packet pos (fun i => acRole (A j i) (C j i)))
      (stream fun j => packet pos (fun i => bcRole (B j i) (C j i))) := by
  have h := trio_list (s := 0) hp (108*bits)
    (fun j => packet pos (fun i => abRole (A j i) (B j i)))
    (fun j => packet pos (fun i => acRole (A j i) (C j i)))
    (fun j => packet pos (fun i => bcRole (B j i) (C j i)))
    (pos := pos) (u := u) (v := v) (by
      intro j; rw [Nat.zero_add]
      exact trio_packet pos u v j.val (A j) (B j) (C j))
  rw [Nat.zero_add] at h
  exact h

theorem triangle {V : Type} {g : ℕ} {G : Tripartite V g} {i l r : Fin g}
    (pos : 0 < bits) (u v : ℤ) (hp : 0 < p) (code : V → Fin p → Bits bits)
    (forms : G.Forms i l r) :
    let F := G.family code
    Trio pos u v 0 (origin bits p)
      (F.outerList pos ⟨l.val,by omega⟩) (F.centerList pos i) (F.outerList pos ⟨g+r.val,by omega⟩) := by
  obtain ⟨a,b,c⟩ := forms
  simp only [Family.outerList,Family.centerList,Family.outer_ab _ l,Family.outer_bc _ r]
  unfold Family.centerRole
  simp only [Tripartite.family,Tripartite.encode,a,b,c]
  exact trio_stream pos u v hp (code (G.ab l).1) (code (G.bc r).1) (code (G.bc r).2)

end FccHP.Stack
