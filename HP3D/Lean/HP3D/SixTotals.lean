module

public import HP3D.SixStreak

/-! Exact generator counts before the row margins. The covalent correction splits into retained and restored edges. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns FaceRows
namespace Parse

def gross (f : Gaps → ℕ) : Line → ℕ
  | .last _ => 0
  | .cons _ w l => f w + gross f l

theorem solid_zero (m : ℕ) : positives (solid m) = 0 := by
  have e := size_count (solid m) 1
  simp only [solid,zeros,List.length_singleton] at e ⊢
  omega

variable {l : Line}

theorem Exact.count (h : Exact l) :
    positives l.word+1 = l.chunks.length + gross countRun l := by
  induction l with
  | last c => simp [Line.word,Line.chunks,gross,solid_zero]
  | cons c w l ih =>
    have := ih h.2
    have a := h.1.buffer.2
    rw [Line.word,positives_add,positives_add,solid_zero,Line.chunks,List.length_cons,gross,
      countRun]
    omega

theorem Exact.covalent (h : Exact l) :
    l.word.length - positives l.word + l.chunks.length =
      tally Chunk.m l.chunks + restored l := by
  induction l with
  | last c =>
    have := c.large
    simp [Line.word,Line.chunks,tally,restored,solid]
    have e := solid_zero c.m
    unfold solid at e
    omega
  | cons c w l ih =>
    have := ih h.2
    have := LocalPath.slots_count w
    have := LocalPath.slots_count l.word
    have := c.large
    rw [Line.word,List.length_append,List.length_append,positives_add,positives_add,
      solid_zero,Line.chunks,List.length_cons,tally_cons,restored,FaceRows.bonds,solid,List.length_replicate]
    omega

theorem Exact.streak (h : Exact l) (b : Bool) :
    requests b (sizes 1 l.word) = gross countHH l := by
  induction l generalizing b with
  | last c =>
    rw [Line.word,single (by have := c.large; omega),reset c.large]
    rfl
  | cons c w l ih =>
    obtain ⟨s,_,u,_,r,_⟩ := split_data h.1
    have t (b : Bool) : requests b (sizes 1 l.word) = requests true (sizes 1 l.word) :=
      (ih h.2 b).trans (ih h.2 true).symm
    rw [Line.word,u,single (by have := c.large; omega),List.singleton_append,
      List.cons_append,reset c.large,separated t,ih h.2,gross,r]

theorem Exact.hydro (h : Exact l) :
    l.word.length+1 = tally Chunk.m l.chunks + restored l + gross countRun l := by
  have := h.count
  have := h.covalent
  have := LocalPath.slots_count l.word
  omega

end Parse

end Tiles

end HP3D.Profile.Runs
