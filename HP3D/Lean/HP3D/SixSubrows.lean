module

public import HP3D.SixRefunds

/-! Any interval of whole chunks retains the mark and cut estimates. Starting in the opposite parity costs at most one extra unmatched special run. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

variable {a : Chunk} {f : Bool} {s : List Chunk}

theorem Planned.tail (h : Planned (a::s) f) : Planned s (!f) := by
  cases s with
  | nil => trivial
  | cons => exact h.2.2

theorem Planned.pre {t : List Chunk} (h : Planned (s++t) f) : Planned s f := by
  induction s generalizing f with
  | nil => trivial
  | cons a s ih =>
    have d := ih h.tail
    cases s with
    | nil => trivial
    | cons b s => exact ⟨h.1,h.2.1,d⟩

theorem Planned.mid (p q : List Chunk) (h : Planned (p++s++q) f) :
    ∃ b, Planned s b := by
  have e := h.pre
  clear h
  induction p generalizing f with
  | nil => exact ⟨f,e⟩
  | cons _ _ ih => exact ih e.tail

theorem internal_cut (a : Chunk) : short a = 1 ↔
    a.n=2 ∧ a.cutL=true ∧ a.cutR=true := by
  have := a.large
  simp only [short,Chunk.cutL,Chunk.cutR,decide_eq_true_eq,a.size]
  split_ifs <;> simp_all
  omega

def noLeft : List Chunk → Prop
  | [] => True
  | a::_ => a.markL = false

def noRight : List Chunk → Prop
  | [] => True
  | [a] => a.markR = false
  | _::b::s => noRight (b::s)

theorem bounded (s : List Chunk) (f : Bool) :
    noLeft (arrange s f false) ∧ noRight (arrange s f false) := by
  constructor
  · cases s with
    | nil => trivial
    | cons a s =>
      simp only [arrange,noLeft,Chunk.markL,Chunk.assign,decideMark]
      split_ifs <;> simp_all
  suffices ∀ b, noRight (arrange s f b) from this false
  induction s generalizing f with
  | nil => exact fun _ => trivial
  | cons a s ih =>
    intro b
    cases s with
    | nil =>
      simp only [arrange,noRight,Chunk.markR,Chunk.assign,decideMark,leftCut]
      split_ifs <;> simp_all
    | cons => exact ih _ _

end Tiles

end HP3D.Profile.Runs
