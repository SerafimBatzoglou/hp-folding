module

public import CubicHP.RowEdits

/-! Add the signed budgets of the actual maximizing partition. Count
the left endpoint of each interval and one final real marker. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Bands Opt

structure Action where
  width : ℕ
  code : ℕ
  long : Bool
  deriving Repr

namespace Action

def rule (a : Action) := recipe a.code
def added (a : Action) := a.rule.added a.long
def kept (a : Action) := a.width - a.rule.killed + a.added

def tile (a : Action) : Tile :=
  let r := a.rule
  if b : Allowed r.column (r.twice a.long) (r.delta a.long) then
    ⟨r.column,r.twice a.long,r.delta a.long,b⟩
  else ⟨.zero,0,0,by decide⟩

structure OK (a : Action) : Prop where
  fits : a.rule.Fits a.width
  allowed : Allowed a.rule.column (a.rule.twice a.long) (a.rule.delta a.long)

variable {a : Action}

theorem OK.tile_eq (e : a.OK) :
    a.tile = ⟨a.rule.column,a.rule.twice a.long,a.rule.delta a.long,e.allowed⟩ := by
  simp [tile,e.allowed]

theorem OK.positive (e : a.OK) : 0 < a.kept := by
  unfold kept
  have := e.fits.1
  omega

theorem OK.budget (e : a.OK) (l h : Bool) :
    Slide.Edit a.width (a.tile.offer l h) a.kept a.added a.rule.gross := by
  have b := e.fits.1
  have d : a.width + a.added - a.kept = a.rule.killed := by unfold kept; omega
  rw [e.tile_eq]
  constructor
  · unfold kept; omega
  · rw [d]
    simp [Tile.offer,Recipe.delta,added]
  · rw [d]
    simp only [Tile.offer,Recipe.twice,added]
    push_cast
    ring

end Action

def action (s : Stream) (m : Opt.Move) : Action :=
  ⟨m.width,m.pick.tag,!(short (entry s (m.width-1)))⟩

def issue : Stream → List Opt.Move → List Action
  | _,[] => []
  | s,m::ms => action s m :: issue (s.drop m.width) ms

def script (l h : Bool) (s : Stream) := issue s (plan l h s)

def markers (xs : List Action) := (xs.map Action.kept).sum + 1
def extras (xs : List Action) := (xs.map Action.added).sum
def bonuses (xs : List Action) := (xs.map (fun a => a.rule.gross)).sum
def tiling (xs : List Action) := xs.map Action.tile

structure Account (l h : Bool) (s : Stream) (xs : List Action) (n : ℕ) : Prop where
  valid : ∀ a ∈ xs, a.OK
  width : (xs.map Action.width).sum = s.length
  price : (Bands.total l h (tiling xs)).price = n
  edit : Slide.Edit (s.length+1) (Bands.total l h (tiling xs)) (markers xs) (extras xs) (bonuses xs)

variable {l h : Bool} {s : Stream} {ds : List Opt.Move}

theorem account (p : Follows l h s ds) : Account l h s (issue s ds) (value ds) := by
  induction p with
  | nil => exact ⟨by simp [issue],rfl,rfl,Slide.Edit.plain _ _ _⟩
  | @cons u v q ds b g _ ih =>
    let a := action (u++v) ⟨u.length,q⟩
    let xs := issue v ds
    obtain ⟨fits,pays⟩ := safe g b
    have good : a.OK := ⟨fits,pays.2 a.long⟩
    have e : issue (u++v) (⟨u.length,q⟩::ds) = a::xs := by
      simp only [issue,List.drop_left,a,xs]
    rw [e]
    constructor
    · intro r m
      rcases List.mem_cons.mp m with rfl|t
      · exact good
      exact ih.valid _ t
    · simp only [List.map_cons,List.sum_cons,List.length_append,xs,ih.width]
      rfl
    · simp only [tiling,List.map_cons,Bands.total,value,good.tile_eq,Tile.offer]
      rw [show weightOf a.rule.column l h = q.fee from pays.1]
      exact congrArg (q.fee + ·) ih.price
    · have r := (good.budget l h).add ih.edit
      rw [List.length_append,Nat.add_assoc]
      have m : markers (a::xs) = a.kept + markers xs := by
        simp [markers,Nat.add_assoc]
      rw [m]
      exact r

theorem selected (l h : Bool) (s : Stream) :
    Account l h s (script l h s) (value (plan l h s)) :=
  account (follows _ _ _)

end CubicHP.Ratio.Frontier.Interval.Edit
