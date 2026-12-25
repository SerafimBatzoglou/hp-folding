module

public import HP3D.DepthSequence

/-! The column profile extends by the comparison endpoint exactly at index n. Identify the list value with its finite sum of charges. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Posts

def seq (p : ℕ → Post) (n : ℕ) := (List.range n).map p

theorem step (p : ℕ → Post) (n : ℕ) : seq p (n+1) = p 0 :: seq (fun i => p (i+1)) n := by
  rw [seq,List.range_succ_eq_map,List.map_cons,List.map_map]; rfl

theorem head (p : ℕ → Post) (n : ℕ) :
    (seq p n).headD (p n) = p 0 := by
  cases n with
  | zero => rfl
  | succ n => rw [step]; rfl

theorem formula {p : ℕ → Post} {n k : ℕ} (e : p n=cap k) :
    value k (seq p n) = ∑ i ∈ range n, (p i).worth (p (i+1)) := by
  induction n generalizing p with
  | zero => simp [seq,value]
  | succ n ih =>
    rw [step,value,ih (p:=fun i => p (i+1)) e,sum_range_succ']
    have a := head (fun i => p (i+1)) n
    rw [e] at a
    rw [a,add_comm]

theorem amount {p : ℕ → Post} {n k : ℕ} (e : p n=cap k) :
    value k (seq p n) = 3*((∑ i ∈ range n, (p i).mass:ℕ):ℤ)-2*n-
      ((∑ i ∈ range n, (p i).fee (p (i+1)):ℕ):ℤ) := by
  rw [formula e]
  simp only [Post.worth,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_sum]
  ring

end Posts

namespace Block

variable {k : ℕ} (b : Block k)

def post (i : ℕ) : Post := ⟨b.toChoice.low i,b.toChoice.high k i⟩
def posts := Posts.seq b.post b.n

theorem end_post : b.post b.n=Posts.cap k := by
  simp [post,Posts.cap,Choice.low,Choice.high]

theorem legal : Posts.Valid k b.posts := by
  intro p h
  obtain ⟨i,g,rfl⟩ := List.mem_map.mp h
  have m := b.ok.bounds i (List.mem_range.mp g)
  exact ⟨m.2.2,m.1,m.2.1⟩

theorem formula : Posts.value k b.posts = 3*(b.count:ℤ)-2*b.n-
    ((∑ i ∈ range b.n, (b.post i).fee (b.post (i+1)):ℕ):ℤ) := by
  rw [posts,Posts.amount b.end_post,count,← b.ok.mass]
  rfl

end Block

end HP3D.Profile.Runs.Depth
