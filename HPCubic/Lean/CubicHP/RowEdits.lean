module

public import CubicHP.RowSource

/-! A route and signed marker budget for every physical offer.
The arithmetic below concerns the required bonuses. Realization
of these bonuses by a walk is a separate geometric obligation. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Bands Opt

inductive Route where
  | idle
  | lead
  | join
  | delay
  | pad
  | across
  | spaced
  | offset
  | higher
  | five
  | bridge
  | arches
  | relaxed
  | exchange
  | direct3
  | direct4
  | before_pair
  | pair
  | hook
  | revisit
  | revisit_end
  | twice
  | plain
  | cube
  | ret
  | closed
  | bend
  | entry
  | short
  | narrow
  | trio
  | repeatTile
  | shifted
  | early
  | late
  | direct5
  | notch
  deriving Repr, DecidableEq

structure Recipe where
  route : Route
  column : Kind
  deleted : List ℕ
  anchor : ℕ
  bonus : ℕ
  direct : Bool
  padLong : Bool
  deriving Repr

/-- Original marker offsets start at zero. A direct credit belongs
to the last interval's start. When required, insert a dummy two
steps into the last interval if it is long. -/
def recipe : ℕ → Recipe
  | 1 => ⟨.lead,.u35,[],0,1,false,false⟩
  | 2 => ⟨.join,.plain15,[1],0,2,false,false⟩
  | 3 => ⟨.delay,.u70,[],1,2,false,false⟩
  | 4 => ⟨.pad,.u70,[],0,2,false,false⟩
  | 5 => ⟨.pad,.plain15,[],1,2,false,true⟩
  | 6 => ⟨.pad,.u70,[],1,2,false,false⟩
  | 7 => ⟨.across,.plain15,[2],0,2,false,false⟩
  | 8 => ⟨.spaced,.u50,[1],0,3,false,false⟩
  | 88 => ⟨.offset,.u85,[1],0,4,false,false⟩
  | 89 => ⟨.offset,.u120,[1],0,4,true,false⟩
  | 90 => ⟨.higher,.u85,[1],0,4,false,false⟩
  | 91 => ⟨.higher,.u50,[1],0,3,false,false⟩
  | 92 => ⟨.five,.u65,[1,3],0,5,false,false⟩
  | 93 => ⟨.bridge,.u50,[1],0,3,false,false⟩
  | 94 => ⟨.arches,.u100,[1,2],0,6,false,false⟩
  | 95 => ⟨.arches,.u100,[1,3],0,6,false,false⟩
  | 96 => ⟨.arches,.u100,[1,3],0,6,false,false⟩
  | 97 => ⟨.arches,.u100,[1,2],0,6,false,false⟩
  | 98 => ⟨.relaxed,.u50,[1],0,3,false,false⟩
  | 99 => ⟨.relaxed,.u85,[1],0,4,false,false⟩
  | 100 => ⟨.exchange,.u35,[1],0,4,false,true⟩
  | 101 => ⟨.exchange,.u85,[1],0,4,false,false⟩
  | 102 => ⟨.direct3,.u50,[1],0,3,false,false⟩
  | 103 => ⟨.direct3,.u85,[1],0,4,false,false⟩
  | 104 => ⟨.direct4,.u100,[1,3],0,6,false,false⟩
  | 105 => ⟨.direct4,.u65,[1,3],0,5,false,false⟩
  | 107 => ⟨.before_pair,.u50,[1],0,3,false,false⟩
  | 108 => ⟨.relaxed,.u50,[1],0,3,false,false⟩
  | 109 => ⟨.pair,.u85,[1],0,4,false,false⟩
  | 110 => ⟨.pair,.u120,[1],0,5,false,false⟩
  | 112 => ⟨.hook,.u50,[1],0,3,false,false⟩
  | 113 => ⟨.hook,.u85,[1],0,4,false,false⟩
  | 114 => ⟨.hook,.u85,[1],0,4,false,false⟩
  | 115 => ⟨.hook,.u120,[1],0,5,false,false⟩
  | 116 => ⟨.revisit,.u50,[1],0,3,false,false⟩
  | 117 => ⟨.revisit_end,.u85,[1],0,4,false,false⟩
  | 118 => ⟨.twice,.u50,[1],0,3,false,false⟩
  | 119 => ⟨.twice,.u85,[1],0,3,true,false⟩
  | 120 => ⟨.plain,.u35,[],0,1,false,false⟩
  | 121 => ⟨.pad,.plain15,[],0,2,false,true⟩
  | 122 => ⟨.pad,.plain15,[],1,2,false,true⟩
  | 123 => ⟨.cube,.u45,[1,2,3],0,6,false,false⟩
  | 124 => ⟨.ret,.return15,[1],0,2,false,false⟩
  | 125 => ⟨.closed,.u50,[1],0,3,false,false⟩
  | 126 => ⟨.bend,.u50,[1],0,3,false,false⟩
  | 127 => ⟨.bend,.u85,[1],0,3,true,false⟩
  | 128 => ⟨.bend,.u50,[1],0,3,false,false⟩
  | 129 => ⟨.bend,.u85,[1],0,3,true,false⟩
  | 130 => ⟨.bend,.plain15,[1],0,2,false,false⟩
  | 131 => ⟨.bend,.u50,[1],0,2,true,false⟩
  | 132 => ⟨.entry,.u85,[1],0,4,false,false⟩
  | 133 => ⟨.entry,.u120,[1],0,4,true,false⟩
  | 134 => ⟨.short,.plain15,[2],0,2,false,false⟩
  | 135 => ⟨.short,.u50,[2],0,2,true,false⟩
  | 136 => ⟨.narrow,.u85,[1],0,4,false,false⟩
  | 137 => ⟨.narrow,.u120,[1],0,4,true,false⟩
  | 138 => ⟨.trio,.u50,[1],0,3,false,false⟩
  | 139 => ⟨.trio,.u85,[1],0,3,true,false⟩
  | 140 => ⟨.pair,.u85,[1],0,4,false,false⟩
  | 143 => ⟨.across,.u50,[2],0,3,false,false⟩
  | 144 => ⟨.pad,.u70,[],0,2,false,false⟩
  | 145 => ⟨.pad,.u70,[],1,2,false,false⟩
  | 146 => ⟨.lead,.u35,[],0,1,false,false⟩
  | 148 => ⟨.pair,.u35,[1],0,4,false,true⟩
  | 149 => ⟨.pair,.u70,[1],0,5,false,true⟩
  | 150 => ⟨.pair,.u120,[1],0,5,false,false⟩
  | 151 => ⟨.pair,.u85,[1],0,4,false,false⟩
  | 152 => ⟨.repeatTile,.u150,[2,3,4],0,9,false,false⟩
  | 154 => ⟨.shifted,.u150,[1,2,4],0,9,false,false⟩
  | 155 => ⟨.early,.u80,[1,2,3],0,7,false,false⟩
  | 156 => ⟨.late,.u80,[1,2,3],0,7,false,false⟩
  | 158 => ⟨.direct5,.u120,[1],0,5,false,false⟩
  | 159 => ⟨.notch,.notch,[1,2,3],0,5,false,false⟩
  | 160 => ⟨.notch,.notch,[1,2,3],0,5,false,false⟩
  | 161 => ⟨.exchange,.u70,[1],0,4,false,false⟩
  | _ => ⟨.idle,.zero,[],0,0,false,false⟩

namespace Recipe

def killed (r : Recipe) := r.deleted.length
def gross (r : Recipe) := r.bonus + r.direct.toNat
def added (r : Recipe) (long : Bool) := (r.padLong && long).toNat
def delta (r : Recipe) (long : Bool) : ℤ := r.killed - (r.added long : ℤ)
def twice (r : Recipe) (long : Bool) : ℤ :=
  2*(r.gross:ℤ) - 3*((r.killed:ℤ) + r.added long)

instance (t : Kind) (g d : ℤ) : Decidable (Allowed t g d) := by
  cases t <;> simp only [Allowed,Ordinary] <;> infer_instance

def Fits (r : Recipe) (n : ℕ) : Prop :=
  r.killed < n ∧ r.deleted.Nodup ∧ (∀ i ∈ r.deleted, 0 < i ∧ i < n) ∧
  r.anchor < n ∧ r.anchor ∉ r.deleted ∧ r.bonus ≤ 9 ∧
  (r.direct → r.anchor+1 < n ∧ ∀ i ∈ r.deleted, i+1 < n) ∧
  (r.padLong → ∀ i ∈ r.deleted, i+1 < n)

instance (r : Recipe) (n : ℕ) : Decidable (r.Fits n) := by unfold Fits; infer_instance

theorem Fits.mono {r : Recipe} {n m : ℕ} (a : r.Fits n) (e : n ≤ m) : r.Fits m := by
  obtain ⟨k,u,v,w,x,y,d,p⟩ := a
  exact ⟨lt_of_lt_of_le k e,u,fun i b => ⟨(v i b).1,lt_of_lt_of_le (v i b).2 e⟩,
    lt_of_lt_of_le w e,x,y,fun t => ⟨lt_of_lt_of_le (d t).1 e,
      fun i b => lt_of_lt_of_le ((d t).2 i b) e⟩,fun t i b => lt_of_lt_of_le (p t i b) e⟩

def Pays (r : Recipe) (l h : Bool) (fee : ℕ) : Prop :=
  weightOf r.column l h = fee ∧ ∀ b : Bool, Allowed r.column (r.twice b) (r.delta b)

instance (r : Recipe) (l h : Bool) (fee : ℕ) : Decidable (r.Pays l h fee) := by
  unfold Pays; infer_instance

end Recipe

def check (l h : Bool) (p : Pattern) : Bool :=
  let r := recipe p.tag
  decide (r.route ≠ .idle ∧ r.Fits p.tests.length ∧ r.Pays l h p.fee)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 3000 in
theorem verified (l h : Bool) : (catalogue l h).all (check l h) := by
  cases l <;> cases h <;> decide +kernel

theorem scan_length {wait : Bool} {ts : List (ℕ → Bool)} {s : Stream}
    (a : scan wait ts s) : ts.length ≤ s.length := by
  induction ts generalizing s with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    obtain ⟨_,_,rfl,_,e⟩ := scan_cons a
    exact Nat.succ_le_succ (ih e)

theorem safe {l h : Bool} {s : Stream} {q : Pick} (a : Legal l h s q) (b : s ≠ []) :
    (recipe q.tag).Fits s.length ∧ (recipe q.tag).Pays l h q.fee := by
  rcases a with rfl | ⟨p,m,t,rfl⟩
  · refine ⟨Recipe.Fits.mono (n := 1) (by decide) (List.length_pos_iff.mpr b),?_⟩
    cases l <;> cases h <;> decide
  · have v := List.all_eq_true.mp (verified l h) p m
    unfold check at v
    obtain ⟨_,f,e⟩ := of_decide_eq_true v
    exact ⟨f.mono (scan_length t),e⟩

end CubicHP.Ratio.Frontier.Interval.Edit
