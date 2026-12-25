module
public import Ratio.Ray

/-! Elementary path composition for sequences of occupied sites. -/
@[expose] public section
namespace Ratio

structure Strand (xs : List Site) (a b : Site) (n : ℕ) : Prop where
  first : xs.head? = some a
  last : xs.getLast? = some b
  size : xs.length = n
  simple : xs.Nodup
  walk : xs.IsChain Adj

namespace Strand
variable {xs ys : List Site} {a b c d : Site} {m n : ℕ}

theorem single (x : Site) : Strand [x] x x 1 := by
  constructor <;> simp

theorem append (u : Strand xs a b m) (v : Strand ys c d n) (h : Adj b c)
    (free : ∀ x ∈ xs, ∀ y ∈ ys, x ≠ y) : Strand (xs ++ ys) a d (m+n) where
  first := by simp [List.head?_append,u.first]
  last := by simp [List.getLast?_append,v.last]
  size := by simp [u.size,v.size]
  simple := List.nodup_append.mpr ⟨u.simple,v.simple,free⟩
  walk := u.walk.append v.walk (by simp [u.last,v.first,h])

theorem push (u : Strand xs b c n) (h : Adj a b) (free : a ∉ xs) :
    Strand (a::xs) a c (n+1) := by
  rw [Nat.add_comm]
  exact (single a).append u h (by rintro x m y hy rfl; exact free ((List.mem_singleton.mp m) ▸ hy))

theorem snoc (u : Strand xs a b n) (h : Adj b c) (free : c ∉ xs) :
    Strand (xs ++ [c]) a c (n+1) :=
  u.append (single c) h (by rintro x hx y m rfl; exact free ((List.mem_singleton.mp m) ▸ hx))

theorem pair (h : Adj a b) : Strand [a,b] a b 2 :=
  (single b).push h (by simp [h.ne])

end Strand

/-- For n+2 sites in two distinct columns, take an outer pair away
and repeat. For an odd count the final three sites use the diagonal. -/
def zig (a b d : Site) : ℕ → List Site
  | 0 => [a,b]
  | 1 => if Adj (a+d) b then [a,a+d,b] else [a,b+d,b]
  | n+2 => a :: (zig (a+d) (b+d) d n ++ [b])

theorem zig_spec {a b d : Site} (h : Across a b d) (n : ℕ) :
    Strand (zig a b d n) a b (n+2) ∧
      ∀ x ∈ zig a b d n, Ray a d x ∨ Ray b d x := by
  induction n using Nat.twoStepInduction generalizing a b with
  | zero =>
    rw [zig]
    exact ⟨.pair h.adj,by simp [Ray.here]⟩
  | one =>
    rw [zig]
    have aa := forward h.dir a
    have bb := forward h.dir b
    split
    · rename_i q
      refine ⟨(Strand.pair q).push aa (by simp [h.adj.ne,aa.ne]),?_⟩
      simp [Ray.here,(Ray.here (a+d) d).back]
    · rename_i q
      refine ⟨(Strand.pair bb.symm).push (h.bridge.resolve_left q)
        (by simp [h.adj.ne,h.ba.symm]),?_⟩
      simp [Ray.here,(Ray.here (b+d) d).back]
  | more n ih _ =>
    obtain ⟨s,r⟩ := ih h.next
    have na : a ∉ zig (a+d) (b+d) d n := fun m => (h.avoid (r _ m)).1 rfl
    have nb : b ∉ zig (a+d) (b+d) d n := fun m => (h.avoid (r _ m)).2 rfl
    rw [zig]
    refine ⟨(s.snoc (forward h.dir b).symm nb).push (forward h.dir a)
      (by simp [na,h.adj.ne]),?_⟩
    intro x m
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at m
    rcases m with rfl|m|rfl
    · exact Or.inl (Ray.here _ _)
    · exact (r _ m).imp Ray.back Ray.back
    · exact Or.inr (Ray.here _ _)

end Ratio
