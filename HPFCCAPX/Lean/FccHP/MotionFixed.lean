module

public import FccHP.MotionPartner

/-! Fix the four dispatch bits. The returned direction toggles on a move, while a lazy port leaves every field untouched. -/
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

theorem tagged (p : Graph src B) (v : Value src (fun s => (z s).val))
    (r : Value src (fun s => (d s).val)) (a b c e : Bool) :
    HighCost src B (fun s => Normalize.motion (B s).src (z s,a,b,c,e,d s)) := by
  cases a
  · exact ⟨v,Code.map (e := Number.fin degree) (x := d) r
      Number.tags (fun j => (false,b,c,e,j))⟩
  cases c
  · cases e
    · have w := tag _ (equality (z := z) (d := d) p v r b) true (!b) false false
      cases b <;> exact w
    have w := tag _ (partner (z := z) (d := d) p v r b) true (!b) false true
    cases b <;> exact w
  have w := tag _ (global (z := z) (d := d) p v r b) true (!b) true e
  cases b <;> cases e <;> exact w

theorem fixedTag (p : Graph src B) (v : Value src (fun s => (z s).val))
    (a : Mix.Tags) :
    HighCost src B (fun s => Normalize.motion (B s).src (z s,a)) := by
  obtain ⟨a,b,c,e,d⟩ := a
  exact tagged (z := z) (d := fun _ => d) p v (constant _ d.val) a b c e

end FccHP.Motion
