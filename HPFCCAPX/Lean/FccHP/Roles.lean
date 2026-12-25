module

public import FccHP.ProgramSpan

/-! The four exact schedules from SEVEN. Units contain three rows,
so the six-unit test starting at s covers [s,s+18). -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits : ℕ} {pos : 0 < bits} {d s r e : ℕ} {xs ys : List (Tag (period bits))}

inductive Role where
  | donor
  | outer
  | borrower
  | central
  deriving DecidableEq, Repr

def testWord (pos : 0 < bits) (s : ℕ) : Role → List (Tag (period bits))
  | .donor =>
    excursion pos s (s+3) ++ single pos (s+3) (s+9) ++ excursion pos (s+9) (s+12) ++
      excursion pos (s+12) (s+15) ++ excursion pos (s+15) (s+18)
  | .outer => excursion pos s (s+12) ++ excursion pos (s+12) (s+18)
  | .borrower =>
    single pos s (s+3) ++ excursion pos (s+3) (s+6) ++ excursion pos (s+6) (s+9) ++
      single pos (s+9) (s+18)
  | .central => single pos s (s+18)

theorem test_span (a : Role) (start : s%3 = 0) : Span pos 0 s (s+18) (testWord pos s a) := by
  cases a <;> rw [testWord]
  · have p := excursion_span (pos := pos) (s := s) (e := s+3) (by omega) start (by omega)
    have q := p.append (single_span (e := s+9) (by omega))
    have r := q.append (excursion_span (e := s+12) (by omega) (by omega) (by omega))
    have t := r.append (excursion_span (e := s+15) (by omega) (by omega) (by omega))
    exact t.append (excursion_span (by omega) (by omega) (by omega))
  · have p := excursion_span (pos := pos) (s := s) (e := s+12) (by omega) start (by omega)
    exact p.append (excursion_span (by omega) (by omega) (by omega))
  · have p := single_span (pos := pos) (s := s) (e := s+3) (by omega)
    have q := p.append (excursion_span (e := s+6) (by omega) (by omega) (by omega))
    have r := q.append (excursion_span (e := s+9) (by omega) (by omega) (by omega))
    exact r.append (single_span (by omega))
  · exact single_span (by omega)

def abRole (a b : Bool) : Test → Role
  | .A i => if i = a then .donor else .outer
  | .B i => if i = b then .donor else .outer
  | .C _ => .outer

def bcRole (b c : Bool) : Test → Role
  | .A _ => .outer
  | .B i => if i = !b then .donor else .outer
  | .C i => if i = c then .donor else .outer

def acRole (a c : Bool) : Test → Role
  | .A i => if i = a then .borrower else .central
  | .B _ => .borrower
  | .C i => if i = c then .borrower else .central

theorem ac_asks (a c : Bool) (t : Test) : acRole a c t = .borrower ↔ ask a c t := by
  cases t <;> simp [acRole,ask]

def Outer.role (o : Outer bits) (z : Fin bits) (t : Test) : Role :=
  if o.isAB then abRole (o.first z) (o.second z) t else bcRole (o.first z) (o.second z) t

theorem Outer.gives (o : Outer bits) (z : Fin bits) (t : Test) :
    o.role z t = .donor ↔ o.offers z t := by
  cases t <;> cases b : o.isAB <;> simp [role,offers,b,abRole,bcRole,left,right]
  rename_i i
  cases i <;> cases o.first z <;> decide

end FccHP.Seven
