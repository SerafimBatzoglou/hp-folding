module

public import FccHP.IssueAddress

/-! Take and drop a computed number of bits. These operations separate arbitrary binary strings inside the iteration payload. -/
@[expose] public section
namespace FccHP.Program
open Port (endpoint Fast)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k : S → ℕ} {N n m t : ℕ}

theorem Output.length (p : Output src a) : Value src (fun s => (a s).length) := by
  obtain ⟨w⟩ := Series.compile (F := fun x => unaries x.2.length)
    (Series.unary (lengths home).2 (by decide)) (by decide) (by decide)
  exact p.apply ⟨w.unary⟩

theorem Output.drop (p : Output src a) (q : Value src i) :
    Output src (fun s => (a s).drop (i s)) := by
  let F := fun x : Data × Data => x.2.drop (get x.1 0)
  have n := Port.field home 0
  have w : Series.Word home 7 50 (fun s => F s.1) := by
    constructor
    · exact ((lengths home).2.sub n).congr (fun _ => List.length_drop.symm)
    intro j v
    refine ((v.add n).read true).congr ?_
    intro s
    simp [F,home,cell,List.getElem?_drop,Nat.add_comm]
  exact (q.word.pair p (Series.machine (F := F) w (by decide) (by decide))).congr
    fun s => by simp [F,single]

theorem takeLen (a : Data) (n : ℕ) :
    (if n < a.length then n else a.length) = (a.take n).length := by
  rw [List.length_take,min_def]
  split_ifs <;> omega

theorem takeCell (a : Data) (n j : ℕ) :
    cell a j * flag (j < n) = cell (a.take n) j := by
  by_cases h : j < n <;> simp [flag,cell,h]

theorem Output.take (p : Output src a) (q : Value src i) :
    Output src (fun s => (a s).take (i s)) := by
  let F := fun x : Data × Data => x.2.take (get x.1 0)
  have n := Port.field home 0
  have w : Series.Word home 10 51 (fun s => F s.1) := by
    constructor
    · have u := (lengths home).2
      refine (((n.lt u).choose n (u.widen (by decide))).widen (by decide : _ ≤ 10)).congr ?_
      intro s
      exact takeLen _ _
    intro j v
    refine ((v.read true).mul (v.lt n)).congr ?_
    intro s
    exact takeCell _ _ _
  exact (q.word.pair p (Series.machine (F := F) w (by decide) (by decide))).congr
    fun s => by simp [F,single]

end FccHP.Program
