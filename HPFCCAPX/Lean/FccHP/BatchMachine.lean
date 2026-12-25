module

public import FccHP.BatchSize

/-! Tabulate any total polynomial-time row machine up to a computed unary count. No bound on accidental outputs outside the intended domain is assumed. -/
@[expose] public section
namespace FccHP.Batch
open Port (endpoint Fast)
open Program
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k : S → ℕ} {N n m t : ℕ}

variable {f : Data → Data}

noncomputable def process (p : TM0ComputableInPolyTime id id f) (n : Data → ℕ) :
    Orbit.Process Data where
  rounds := n
  data := state f
  space := budget p.time
  size a i := size p a (n a) i

theorem machine (p : Fast f) {n : Data → ℕ} (h : Value id n) :
    Fast (fun a => acc f a (n a)) := by
  obtain ⟨w,⟨u⟩,e⟩ := update p
  obtain ⟨m⟩ := p
  let P := process m n
  obtain ⟨q⟩ := P.iterate u (fun x j _ => e x j)
  obtain ⟨b⟩ := start f h
  let r : TM0ComputableInPolyTime id P.src id :=
    Keep.retype b id (fun _ => rfl) (fun _ => rfl)
  obtain ⟨g,⟨j⟩,z⟩ := extract f n
  exact ⟨Keep.retype ((r.comp q).comp j) id (fun _ => rfl) z⟩

theorem accumulate (p : Fast f) (h : Value src i) :
    Output src (fun s => acc f (src s) (i s)) := by
  obtain ⟨n,r,e⟩ := Program.extend (src := id) src h
  exact ⟨_,machine p r,fun s => congrArg _ (e s)⟩

theorem accEq (f : Data → Data) (a : Data) (n : ℕ) :
    acc f a n = Series.join (fun j : Fin n => f (request j.val a)) := by
  induction n with
  | zero => simp [acc,Series.join]
  | succ n ih =>
    rw [acc,ih,Series.join,Series.join,List.ofFn_succ']
    simp [List.concat_eq_append]

end FccHP.Batch
