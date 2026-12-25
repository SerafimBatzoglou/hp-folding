module

public import HP3D.EvenPrice

/-! Common job changes for CASCADE and SHIFTED_BYPASS. Both send a sequence of transverse bases one step forward. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

open Slide Tier
namespace Relay

inductive Role
  | keep
  | start
  | pass
  | finish
  | draw
  | slideSingle
  | slideLong
  | resumeSingle
  | resumeLong
  deriving DecidableEq

namespace Role

def prior : Role → Job
  | keep => .off
  | start => .one .lift
  | pass | finish => .one .away
  | draw | slideSingle => .two .save
  | slideLong => .two .skip
  | resumeSingle | resumeLong => .off

def output : Role → Job
  | keep => .off
  | start | pass | slideSingle | slideLong => .one .shift
  | finish => .one .last
  | draw | resumeLong => .one .away
  | resumeSingle => .one .one

def edit (r : Role) (j : Job) := if r = keep then j else r.output

def pairs (r t : Role) :=
  ((r = draw ∨ r = slideSingle) ∧ t = resumeSingle) ∨
    (r = slideLong ∧ t = resumeLong)

def first (r : Role) := r = draw ∨ r = slideSingle ∨ r = slideLong
def second (r : Role) := r = resumeSingle ∨ r = resumeLong
def ordinary (r : Role) := r = start ∨ r = pass ∨ r = finish
def relay (r : Role) := r = start ∨ r = pass
def needs (r : Role) := r = pass ∨ r = finish ∨ r = slideSingle ∨ r = slideLong

theorem live (r : Role) {j : Job} (e : j ≠ .off) : r.edit j ≠ .off := by
  cases r <;> simp [edit,output,e]

theorem head_ok {r : Role} (a : first r) {j : Duo} {m n : ℕ}
    (d : r.prior = .two j) (h : j.accepts m n) :
    ∃ g, r.output = .one g ∧ g.accepts m := by
  rcases a with rfl|rfl|rfl <;> cases d <;>
    exact ⟨_,rfl,h.1⟩

theorem second_ok {r t : Role} (a : pairs r t) {j : Duo} {m n : ℕ}
    (d : r.prior = .two j) (h : j.accepts m n) :
    ∃ g, t.output = .one g ∧ g.accepts n := by
  rcases a with ⟨rfl|rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases d <;>
    exact ⟨_,rfl,h.2⟩

theorem normal_ok {r : Role} (a : ordinary r) {j : Solo} {m : ℕ}
    (d : r.prior = .one j) (h : j.accepts m) :
    ∃ g, r.output = .one g ∧ g.accepts m := by
  rcases a with rfl|rfl|rfl <;> cases d <;> exact ⟨_,rfl,h⟩

end Role

def act (r : ℕ → Role) (b : Jobs) : Jobs := fun i => (r i).edit (b i)

structure Matches (a : Gaps) (r : ℕ → Role) (b : Jobs) : Prop where
  typed : ∀ i, r i ≠ .keep → i < a.length ∧ b i = (r i).prior
  forward : ∀ i, (r i).first → Role.pairs (r i) (r (i+1))
  backward : ∀ i, (r i).second → ∃ j, i = j+1 ∧ Role.pairs (r j) (r i)

end Relay
end
end HP3D.Lower.Patch
