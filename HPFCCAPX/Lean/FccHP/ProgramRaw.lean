module

public import FccHP.RotationEquality

/-! Total polynomial-time extensions of semantic outputs from one common raw source. The source need not encode its domain injectively. -/
@[expose] public section
namespace FccHP.Program
open Port (endpoint Fast)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k : S → ℕ} {N n m t : ℕ}

def Output (src a : S → Data) :=
  ∃ f, Fast f ∧ ∀ s, f (src s) = a s

def Value (src : S → Data) (i : S → ℕ) :=
  Output src (fun s => unaries (i s))

theorem input (src : S → Data) : Output src src :=
  ⟨id,⟨Stream.second.unary⟩,fun _ => rfl⟩

theorem Output.congr (p : Output src a) (h : ∀ s, a s = b s) : Output src b :=
  (funext h) ▸ p

theorem Value.congr (p : Value src i) (h : ∀ s, i s = j s) : Value src j :=
  (funext h) ▸ p

theorem Output.apply (p : Output src a) {f : Data → Data} (h : Fast f) :
    Output src (fun s => f (a s)) := by
  obtain ⟨g,⟨m⟩,e⟩ := p
  obtain ⟨r⟩ := h
  exact ⟨f ∘ g,⟨m.comp r⟩,fun s => congrArg f (e s)⟩

theorem Output.pair (p : Output src a) (q : Output src b) {f : Data × Data → Data}
    (h : Nonempty (TM0ComputableInPolyTime Machine.pair id f)) :
    Output src (fun s => f (a s,b s)) := by
  obtain ⟨g,⟨m⟩,e⟩ := p
  obtain ⟨l,⟨v⟩,r⟩ := q
  obtain ⟨w⟩ := Keep.both m v
  obtain ⟨z⟩ := h
  exact ⟨fun x => f (g x,l x),⟨w.comp z⟩,fun s => by simp only [e,r]⟩

theorem Output.append (p : Output src a) (q : Output src b) :
    Output src (fun s => a s ++ b s) := by
  obtain ⟨g,⟨m⟩,e⟩ := p
  obtain ⟨l,⟨v⟩,r⟩ := q
  exact ⟨_,GraphRow.join m v,fun s => by rw [e,r]⟩

theorem Value.word (p : Value src i) : Output src (fun s => unaries (i s)) := p

theorem Value.endpoint (p : Value src i) (q : Value src j) :
    Output src (fun s => Port.endpoint (i s) (j s)) :=
  (p.word.append q.word).congr fun s => by rw [Port.endpoint,List.append_nil]

end FccHP.Program
