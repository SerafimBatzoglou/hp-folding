module

public import FccHP.PathCostBinary

/-! A code query follows only one path from a root symbol and an absolute packet index. Each descent preserves the final output. -/
@[expose] public section
namespace FccHP.PathCost
open Port (endpoint Fast)
open Program NPComplete.CookLevin Coding
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {r : ℕ}

structure Node (r : ℕ) where
  level : ℕ
  symbol : Symbol r level
  addr : Address r level

namespace Node

def result (gen : Rules r) (x : Node r) := emit gen x.level x.symbol x.addr
def data (x : Node r) := unaries x.addr.val ++ List.ofFn x.symbol

def down (gen : Rules r) : Node r → Node r
  | ⟨0,a,z⟩ => ⟨0,a,z⟩
  | ⟨k+1,a,z⟩ => ⟨k,gen k (a,(split z).1),(split z).2⟩

def walk (gen : Rules r) (x : Node r) : ℕ → Node r
  | 0 => x
  | k+1 => down gen (walk gen x k)

theorem depth (gen : Rules r) (x : Node r) (k : ℕ) :
    (walk gen x k).level = x.level-k := by
  have a (w : Node r) : (down gen w).level = w.level-1 := by
    rcases w with ⟨_|_,_,_⟩ <;> rfl
  induction k with
  | zero => rfl
  | succ k ih => rw [walk,a,ih,Nat.sub_sub]

theorem same (gen : Rules r) (x : Node r) (k : ℕ) :
    result gen (walk gen x k) = result gen x := by
  have a (w : Node r) : result gen (down gen w) = result gen w := by
    rcases w with ⟨_|_,_,_⟩ <;> rfl
  induction k with
  | zero => rfl
  | succ k ih => rw [walk,a,ih]

theorem done (gen : Rules r) (x : Node r) :
    Keep.strip (walk gen x x.level).data = List.ofFn (result gen x) := by
  rw [← same gen x x.level,data,Keep.strip_ok]
  have h := depth gen x x.level
  rw [Nat.sub_self] at h
  generalize walk gen x x.level = y at *
  rcases y with ⟨l,a,z⟩
  change l = 0 at h
  subst l
  rfl

end Node

end FccHP.PathCost
