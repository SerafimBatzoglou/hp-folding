module

public import HP3D.StripFlexTriple

/-! Verify a sequence of variable-length records. Each accepted item supplies its own paid physical alternative. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Train Burst

namespace Packed
open Burst.Lane HP3D.Wide

def bits (u : ℕ) :=
  let k := Lane.key u
  if k<394 then 25 else if k=394 then 34 else if k=395 then 49 else 66

def decode (h : Tape) (x : Bool) (u : ℕ) :=
  let k := Lane.key u
  if k<350 then basic h x u
  else if k<394 then triple h x u
  else if k=394 then longer h x u
  else if k=395 then premiumPair h x u
  else if k=396 then stretch h x u
  else none

def stream (h : Tape) (x : Bool) : ℕ → ℕ → Option Lane.Bid
  | 0, _ => some Lane.Bid.empty
  | n+1, u =>
    match decode h x u with
    | none => none
    | some b => (stream h x n (u >>> bits u)).map (Lane.Bid.add b)

variable {h : Tape} {x : Bool} {n u : ℕ} {b : Lane.Bid}

theorem decode_ok (e : decode h x u = some b) : Backed Data.side h x b := by
  simp only [decode] at e
  split at e
  · exact basic_ok e
  split at e
  · exact triple_ok e
  split at e
  · exact longer_ok e
  split at e
  · exact premium_ok e
  split at e
  · exact stretch_ok e
  cases e

theorem stream_ok (e : stream h x n u = some b) : Backed Data.side h x b := by
  induction n generalizing u b with
  | zero =>
    simp only [stream,Option.some.injEq] at e
    subst b
    exact vacant ..
  | succ n ih =>
    rw [stream] at e
    split at e
    · cases e
    rename_i a g
    obtain ⟨j,l,rfl⟩ := Option.map_eq_some_iff.mp e
    exact combine (decode_ok g) (ih l)

def build (q : Plan) (p : Lane.Frame) (n u : ℕ) (i j : Lane.Node) : Option Lane.Node :=
  match stream p.h p.x n u with
  | none => none
  | some a => fork q p a i j

theorem build_ok {q : Plan} {p : Lane.Frame} {i j k : Lane.Node}
    (v : Good i.value) (w : Good j.value) (e : build q p n u i j = some k) :
    Good k.value ∧ Edge q Data.side k false i ∧ Edge q Data.side k true j := by
  unfold build at e
  split at e
  · cases e
  rename_i a h
  exact sound (stream_ok h) v w e

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
