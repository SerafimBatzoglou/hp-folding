module

public import HP3D.DepthMass

/-! Select a single placement per run size. Only a zero-priced run can be omitted. The rounding discrepancy is bounded independently of run size. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


variable {k m n : ℕ} {w : Choice}

theorem near (p : 0 < k) (r : 0 < n) (h : n ∈ floors k m) :
    n*k ≤ m+2*k ∧ m ≤ n*k+2*k := by
  have t := Nat.mod_lt m p
  have z := Nat.mod_lt m (show 0 < 2*k by omega)
  have u := Nat.mod_lt (m+k-1) p
  have y := Nat.mod_lt (m+2*k-1) (show 0 < 2*k by omega)
  have a (x d : ℕ) : x/d*d + x%d=x := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have b (x : ℕ) : 2*(x/(2*k))*k+x%(2*k)=x := by
    rw [Nat.mul_assoc,Nat.mul_left_comm]
    exact a _ _
  have := a m k
  have := a (m+k-1) k
  have := b m
  have := b (m+2*k-1)
  simp only [floors,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|e|e
  · omega
  · omega
  · split at e <;> subst n <;> omega
  split at e <;> subst n <;> omega

structure Block (k : ℕ) extends Choice where
  m : ℕ
  ok : Valid toChoice k m
  close : n*k ≤ m+2*k ∧ m ≤ n*k+2*k
  few : q ≤ n*k-m ∧ a ≤ m-n*k

theorem available_block (p : 3 ≤ k) (h : w ∈ options k m) :
    ∃ b : Block k, b.m=m ∧ b.toChoice=w := by
  have v := valid p h
  obtain ⟨n,H,y⟩ := List.mem_flatMap.mp h
  obtain ⟨q,r,a⟩ := List.mem_filterMap.mp y
  unfold attempt at a
  simp only at a
  split_ifs at a <;> cases a
  all_goals
    have r' : q=0 ∨ q=min n (n*k-m) := by simpa using r
    have e : 2 ≤ n := v.wide
    exact ⟨⟨_,m,v,near (n:=n) (by omega) (by omega) H,by dsimp; omega⟩,rfl,rfl⟩

variable {t : Key}

theorem pickup (p : t ∈ keys) :
    best t m=0 ∨ ∃ b : Block t.k, b.m=m ∧ credit t b.toChoice=best t m := by
  rcases attainable t (options t.k m) with a|⟨w,h,e⟩
  · exact .inl a
  obtain ⟨b,d,f⟩ := available_block (Key.data p).1 h
  exact .inr ⟨b,d,by rw [f]; exact e⟩

end HP3D.Profile.Runs.Depth
