module

public import FccHP.MotionSize

/-! Execute the global rotation on all copies, without passing through fiber numbering. -/
@[expose] public section
namespace FccHP.Motion
open Program Mix Normalize
open Port (endpoint Fast)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S : Type} {src : S → Data} {N : S → ℕ} {B : ∀ s, System (N s)}
variable {z : ∀ s, Copy (B s).tests (N s)} {d : S → Fin degree}

theorem global (p : Graph src B) (v : Value src (fun s => (z s).val))
    (r : Value src (fun s => (d s).val)) (b : Bool) :
    LowCost src B (fun s => Rotation.orient b
      (Mix.global (Normalize.count (B s).tests (N s))) (z s,d s)) := by
  have a := (p.count.word.append (v.endpoint r)).apply (Rotation.certified b).1
  exact (a.congr fun s => (Rotation.certified b).2 _ (z s) (d s)).fields

def adjacent (m x : ℕ) := if x < m*2 then (if x%2 = 0 then x+1 else x-1) else x

theorem swap_eq {m n : ℕ} (x : Copy m n) :
    (Normalize.swap m n x).val = adjacent m x.val := by
  obtain ⟨y,rfl⟩ := (idx m n).surjective x
  rw [Normalize.swap,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  rcases y with ⟨i,_|_⟩|p
  · change 1+2*i.val = adjacent m (0+2*i.val)
    unfold adjacent
    split_ifs <;> omega
  · change 0+2*i.val = adjacent m (1+2*i.val)
    unfold adjacent
    split_ifs <;> omega
  change m*2+(finProdFinEquiv p).val = adjacent m (m*2+(finProdFinEquiv p).val)
  unfold adjacent
  split_ifs <;> omega

theorem adjCost (p : Graph src B) (v : Value src (fun s => (z s).val)) :
    Value src (fun s => (Normalize.swap (B s).tests (N s) (z s)).val) := by
  have a := constant src 2
  have r := ((v.mod a).eq (constant src 0)).choose (v.add (constant src 1)) (v.sub (constant src 1))
  exact ((v.lt (p.tests.mul a)).choose r v).congr (fun s => (swap_eq (z s)).symm)

end FccHP.Motion
