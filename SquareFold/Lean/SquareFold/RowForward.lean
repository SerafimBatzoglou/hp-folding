module

public import SquareFold.RowUpdate

/-! The forward pass stores one layer at a time. The table includes
the endpoint of the library's iteration for the extra stop test. -/
@[expose] public section
namespace SquareFold.Sweep.Time
open SquareHP CubicHP.Machine CubicHP.Machine.Stack NPComplete.CookLevin

theorem gain_bound {w : Word} (a b : Row w) : gain a b ≤ w.length*w.length := by
  have size : (hs w).card ≤ w.length := by simpa using Finset.card_le_univ (hs w)
  calc
    gain a b ≤ ∑ _ ∈ hs w ×ˢ hs w, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro _ _
      split <;> omega
    _ = (hs w).card*(hs w).card := by simp
    _ ≤ w.length*w.length := Nat.mul_le_mul size size

def cap (w : Word) (h : ℕ) := 1+h*(w.length*w.length)

theorem value_bound (w : Word) (K h j : ℕ) :
    (Code.graph w K).value h j ≤ cap w h := by
  induction h generalizing j with
  | zero =>
    simp only [Network.value,cap]
    split <;> omega
  | succ h ih =>
    let g := Code.graph w K
    let i := g.parent h j
    change g.offer (g.value h) j i ≤ _
    rw [Network.offer]
    split
    · have a : g.value h i ≤ cap w h := ih _
      have b : g.weight i j ≤ w.length*w.length := gain_bound _ _
      rw [cap,Nat.succ_mul]
      unfold cap at a
      omega
    exact Nat.zero_le _

def layerBits (w : Word) (K h : ℕ) :=
  tableBits (List.ofFn fun j : Fin (Code.size w K+1) => unary ((Code.graph w K).value h j.val))

def space (w : Word) (K h : ℕ) :=
  let u := Code.size w K+1
  2*u+u*(2*cap w h+1)+1

theorem layer_bound (w : Word) (K : ℕ) {i h : ℕ} (b : i ≤ h) :
    (layerBits w K i).length ≤ space w K h := by
  let l := List.ofFn fun j : Fin (Code.size w K+1) => unary ((Code.graph w K).value i j.val)
  have a : ∀ y ∈ l, y.length ≤ cap w h := by
    intro y m
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp m
    rw [unary_length]
    exact (value_bound w K i _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b) _)
  have u := records_bound l _ a
  have e : l.length = Code.size w K+1 := List.length_ofFn
  change (tableBits l).length ≤ _
  rw [tableBits,pairBits_length,unary_length]
  dsimp only [space]
  rw [e] at u ⊢
  omega

variable {U R : Type} {k : U → R} {x : U → Tape} {w : U → Word} {h : U → ℕ}

theorem forward (bits : Fast k x (fun u => input (w u))) (K : ℕ) (length : Count k x h) :
    Layer k x w K h := by
  let a := fun u => layerBits (w u) K
  have n := inputSize bits
  have s := (width n K).succ
  have c := (Count.const k x 1).add (length.mul (n.mul n))
  have room : Count k x (fun u => space (w u) K (h u)) :=
    (((Count.const _ _ 2).mul s).add (s.mul (((Count.const _ _ 2).mul c).succ))).succ
  apply Fast.fold (a := a) length (initial bits K)
  · intro r
    obtain ⟨P,v⟩ := room.bound r
    exact ⟨P,fun u e i b => (layer_bound _ _ b).trans (v u e)⟩
  have d : Layer (tag k h) (fun v => argument x a v.1 v.2.val)
      (fun v => w v.1) K (fun v => v.2.val) := Advance.state k x h a
  exact update ((Advance.source k x h a).trans (bits.pull Sigma.fst)) d

end SquareFold.Sweep.Time
