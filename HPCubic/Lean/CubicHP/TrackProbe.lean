module

public import CubicHP.TrackBulk

/-! Locate the r-th retained H after a primary marker, counted in the
pricing direction. All queries, including off-domain ones, are total. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Run Circle Cost Opt
noncomputable section

def probe (w : Word) (i j : Bool) (q r : ℕ) :=
  let a := index w i (source w j q)
  orient w j (Retain.stamp w (if j then a-r else a+r))

def delayAt (w : Word) (i j : Bool) (q r : ℕ) := probe w i j q r - start w i j q

theorem probe_time {U : Type} {x : U → Bits} {w : U → Word} {q r : U → ℕ}
    (v : Input x w) (i j : Bool) (l : Num x q) (m : Num x r) :
    Num x (fun u => probe (w u) i j (q u) (r u)) := by
  have b := Test.const x (j = true)
  have k : Num x (fun u => source (w u) j (q u)) :=
    b.cond ((v.minorityCount.sub (Num.lit _ 1)).sub l) l
  have a := index_time v i k
  have e := v.stamp (b.cond (a.sub m) (a.add m))
  exact b.cond (v.period.sub e) e

theorem delayAt_time {U : Type} {x : U → Bits} {w : U → Word} {q r : U → ℕ}
    (v : Input x w) (i j : Bool) (l : Num x q) (m : Num x r) :
    Num x (fun u => delayAt (w u) i j (q u) (r u)) :=
  (probe_time v i j l m).sub (start_time v i j l)

variable {w : Word} {i j : Bool} {q : ℕ}

theorem bulk_probe (l : q < minority w-1) (v : entry (row w i j) q ∈ [3,13]) :
    let a := start w i j q
    let b := start w i j (q+1)
    let c := probe w i j q 1
    a+3 ≤ c ∧ c+5 ≤ b ∧ c%2 ≠ a%2 ∧ w[orient w j c]? = some Letter.H := by
  rw [row_entry,ite_eq_left l] at v
  cases j
  · have z := row_edge l i
    obtain ⟨p,r,s,t⟩ := z.bulk (.inl v)
    have := z.opposite (by omega)
    have b : index w i (q+1) < 2 * minority w := z.bound
    exact ⟨r,by
      change Retain.stamp w (index w i q + 1)+5 ≤ Retain.stamp w (index w i (q+1))
      omega,this.1,Retain.isH (show index w i q+1 < 2*minority w by omega)⟩
  let k := minority w-1-1-q
  have y : k < minority w-1 := by unfold k; omega
  have z := row_edge y i
  obtain ⟨p,r,s,t⟩ := z.bulk (.inr v)
  have u := (z.opposite (by omega)).2
  have b : index w i (k+1) < 2*minority w := z.bound
  have f : source w true q = k+1 := by simp [source,k]; omega
  have g : source w true (q+1) = k := by simp [source,k]; omega
  have a := (Retain.spec b).1
  have x : index w i (k+1)-1 < 2*minority w := by omega
  have := period_long w
  simp only [start,center,probe,f,g,orient,ite_true]
  rw [Nat.sub_sub_self (show Retain.stamp w (index w i (k+1)-1) ≤ period w by omega)]
  exact ⟨by omega,by omega,by omega,Retain.isH x⟩

theorem bulk_detour (l : q < minority w-1) (v : entry (row w i j) q ∈ [3,13]) :
    Slide.Board.Detour (delayAt w i j q 1) (start w i j (q+1)-start w i j q) ∧
    w[orient w j (start w i j q + delayAt w i j q 1)]? = some Letter.H := by
  obtain ⟨a,b,c,h⟩ := bulk_probe l v
  have := start_color (show q < minority w by omega) i j
  have := start_color (show q+1 < minority w by omega) i j
  unfold delayAt
  rw [Nat.add_sub_of_le (by omega : start w i j q ≤ probe w i j q 1)]
  exact ⟨⟨by omega,by omega,by omega,by omega⟩,h⟩

end
end CubicHP.Ratio.Frontier.Interval.Edit
