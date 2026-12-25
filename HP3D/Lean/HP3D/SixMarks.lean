module

public import HP3D.SixShape

/-! Give alternate chunks opposite priorities. A preferred pair of special runs therefore marks both facing columns. Other marks still face cuts. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

def decideMark (right before after : Bool) : Option Bool :=
  if right && after then some true else if before then some false
  else if after then some true else none

def Chunk.assign (a : Chunk) (right before after : Bool) : Chunk where
  m := a.m
  large := a.large
  mark := if a.m=3 then decideMark right before after else none
  special := by split <;> simp_all

def leftCut : List Chunk → Bool
  | [] => false
  | c::_ => c.cutL

def arrange : List Chunk → Bool → Bool → List Chunk
  | [], _, _ => []
  | a::s, right, before =>
    a.assign right before (leftCut s) :: arrange s (!right) a.cutR

structure Facing (a b : Chunk) : Prop where
  forward : a.markR = true → b.cutL = true
  backward : b.markL = true → a.cutR = true
  missedR : a.hole = true → b.cutL = false
  missedL : b.hole = true → a.cutR = false

def Matched (right : Bool) (a b : Chunk) :=
  right = true → a.m=3 → b.m=3 → a.markR = true ∧ b.markL = true

def Planned : List Chunk → Bool → Prop
  | [], _ | [_], _ => True
  | a::b::s, right => Facing a b ∧ Matched right a b ∧ Planned (b::s) (!right)

theorem both {a : Chunk} (e : a.m=3) : a.cutL = true ∧ a.cutR = true := by
  simp [Chunk.cutL,Chunk.cutR,Chunk.n,width,columns,e]

theorem adjacent (a b : Chunk) (f l r : Bool) :
    Facing (a.assign f l b.cutL) (b.assign (!f) a.cutR r) := by
  constructor <;> simp only [Chunk.markR,Chunk.markL,Chunk.hole,Chunk.assign]
  · change _ → b.cutL = true
    unfold decideMark
    split_ifs <;> simp_all
  · change _ → a.cutR = true
    unfold decideMark
    split_ifs <;> simp_all
  · change _ → b.cutL = false
    unfold decideMark
    split_ifs <;> simp_all
  change _ → a.cutR = false
  unfold decideMark
  split_ifs <;> simp_all

theorem schedule (s : List Chunk) (f l : Bool) : Planned (arrange s f l) f := by
  induction s generalizing f l with
  | nil => trivial
  | cons a s ih =>
    cases s with
    | nil => trivial
    | cons b s =>
      refine ⟨adjacent a b f l (leftCut s),?_,ih _ _⟩
      rintro rfl ha hb
      change a.m=3 at ha
      change b.m=3 at hb
      simp [leftCut,Chunk.markR,Chunk.markL,Chunk.assign,decideMark,
        ha,hb,(both ha).2,(both hb).1]

theorem same_sizes (s : List Chunk) (f l : Bool) :
    (arrange s f l).map Chunk.m = s.map Chunk.m := by
  induction s generalizing f l with
  | nil => rfl
  | cons a s ih =>
    rw [arrange,List.map_cons,List.map_cons,ih]
    rfl

theorem Facing.depths {a b : Chunk} (h : Facing a b) :
    a.last-1 ≤ b.first ∧ b.first ≤ a.last+1 := by
  have l : a.markR.toNat ≤ b.cutL.toNat := by
    cases e : a.markR
    · exact Nat.zero_le _
    rw [h.forward e]
  have r : b.markL.toNat ≤ a.cutR.toNat := by
    cases e : b.markL
    · exact Nat.zero_le _
    rw [h.backward e]
  have := Returns.bit a.cutR
  have := Returns.bit b.cutL
  unfold Chunk.last Chunk.first Chunk.l Chunk.r
  omega

end Tiles

end HP3D.Profile.Runs
