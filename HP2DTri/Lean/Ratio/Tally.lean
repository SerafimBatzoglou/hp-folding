module
public import Ratio.Known

/-! The six bits around a proposed H point count actual remembered
H neighbors. This check is separate from the covalent debit. -/
@[expose] public section
namespace Ratio.Pack.HMask
open Finset

def atDir (d : Site) : ℕ := (8*d.1+d.2+9).toNat
def sample (a i : ℕ) := (a.testBit i).toNat
def tally (a : ℕ) := sample a 17 + sample a 1 + sample a 10 + sample a 8 +
    sample a 18 + sample a 0
def count (h q : ℕ) := tally (bits h >>> (q + 22))

theorem tally_eq (a : ℕ) :
    tally a = (dirs.filter (fun d => a.testBit (atDir d))).card := by
  have eq : (dirs.filter (fun d => a.testBit (atDir d))).card =
      ∑ d ∈ dirs, sample a (atDir d) := by
    rw [← Nat.mul_one (card _), ← sum_const_nat (m := 1) (f := fun _ => 1) (by simp),
        sum_filter]
    apply sum_congr rfl
    intro d _
    unfold sample
    cases a.testBit (atDir d) <;> rfl
  rw [eq]
  unfold dirs
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
      sum_insert (by decide),sum_insert (by decide),sum_singleton]
  unfold tally
  simp only [Nat.add_assoc]
  rfl

theorem payment {q : ℕ} (hq : allowed q) (h : ℕ) :
    count h q ≤ hits (known h) (xy q) := by
  let a := bits h >>> (q+22)
  let dirs' := dirs.filter (fun d => a.testBit (atDir d))
  have inject : Function.Injective (fun d : Site => xy q+d) := fun _ _ => add_left_cancel
  have sub : dirs'.image (xy q + ·) ⊆ (known h).filter (Adj (xy q)) := by
    intro p hp
    obtain ⟨d,m,rfl⟩ := mem_image.mp hp
    obtain ⟨hd,t⟩ := mem_filter.mp m
    have b := disp_ok hq
    have r := (show ∀ d ∈ dirs, -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1 by
      decide +kernel) d hd
    refine mem_filter.mpr ⟨remembered ?_ ?_,by simpa [Adj]⟩
    · simp only [Prod.fst_add,Prod.snd_add]
      omega
    · unfold a at t
      rw [Nat.testBit_shiftRight] at t
      rw [show address (xy q + d) = q+22+atDir d by
        simp only [address,Prod.fst_add,Prod.snd_add,atDir]; omega]
      exact t
  have bound := card_le_card sub
  rw [card_image_of_injective _ inject] at bound
  rw [count,tally_eq]
  exact bound

namespace Pay
def src (z : ℕ) := field z 0 48
def dst (z : ℕ) := field z 48 48
def disp (z : ℕ) := field z 96 6
def value (z : ℕ) := field z 102 3

def test (z : ℕ) : Bool :=
  allowed (disp z) && keeps (src z) (dst z) (disp z) &&
   decide (value z ≤ count (src z) (disp z))

theorem sound {z : ℕ} (h : test z) :
    (∀ x ∈ known (dst z), x = 0 ∨ xy (disp z) + x ∈ known (src z)) ∧
      value z ≤ hits (known (src z)) (xy (disp z)) := by
  obtain ⟨⟨a,u⟩,v⟩ := (by simpa only [test,Bool.and_eq_true,decide_eq_true_eq] using h :
    (allowed (disp z) = true ∧ keeps (src z) (dst z) (disp z) = true) ∧
    value z ≤ count (src z) (disp z))
  exact ⟨keep a u,v.trans (payment a _)⟩

end Pay
end Ratio.Pack.HMask
