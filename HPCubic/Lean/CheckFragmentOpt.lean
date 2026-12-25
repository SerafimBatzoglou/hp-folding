import CubicHP.RowTrace

/-! Compute the same choices as Opt.plan with explicit sharing of
each previous winner. This avoids branching recursion in the interpreter. -/

open CubicHP.Ratio CubicHP.Ratio.Frontier CubicHP.Ratio.Frontier.Interval.Opt

namespace Replay

def win (f : ℕ → ℕ) (n : ℕ) :=
  (List.range n).foldl (fun k i => if f k ≤ f i then i else k) 0

theorem win_eq (f : ℕ → ℕ) (n : ℕ) : win f n = Search.winner f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold win at *
    rw [List.range_succ,List.foldl_append,ih,Search.winner]
    rfl

def price (ps : List Pattern) (s : Stream) (tab : List ℕ) (j : ℕ) :=
  (select (s.take (j+1)) ps).fee + entry tab j

def scores (ps : List Pattern) : Stream → List ℕ
  | [] => [0]
  | x::xs =>
    let tab := scores ps xs
    let f := price ps (x::xs) tab
    f (win f (xs.length+1)) :: tab

theorem price_eq (l h : Bool) : price (ready l h) = bid l h := rfl

theorem scores_eq (l h : Bool) (s : Stream) : scores (ready l h) s = table l h s := by
  induction s with
  | nil => rfl
  | cons x xs ih => simp only [scores,table,ih,win_eq,price_eq]

theorem drop_eq (l h : Bool) (s : Stream) (i : ℕ) (b : i ≤ s.length) :
    (table l h s).drop i = table l h (s.drop i) := by
  induction i generalizing s with
  | zero => simp
  | succ i ih =>
    cases s with
    | nil => simp at b
    | cons x xs =>
      rw [table,List.drop_succ_cons,List.drop_succ_cons]
      exact ih xs (Nat.le_of_succ_le_succ b)

def moves (ps : List Pattern) : ℕ → Stream → List ℕ → List Move
  | 0,_,_ => []
  | _+1,[],_ => []
  | n+1,x::xs,tab =>
    let f := price ps (x::xs) tab.tail
    let w := win f (xs.length+1) + 1
    ⟨w,select ((x::xs).take w) ps⟩ :: moves ps n ((x::xs).drop w) (tab.drop w)

theorem moves_eq (l h : Bool) (n : ℕ) (s : Stream) :
    moves (ready l h) n s (table l h s) = trace l h n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases s with
    | nil => rfl
    | cons x xs =>
      have t : (table l h (x::xs)).tail = table l h xs := rfl
      simp only [moves,t,price_eq,win_eq,trace]
      have b := width_le l h (x::xs)
      rw [width,choice] at b
      rw [drop_eq _ _ _ _ b,ih]
      rfl

def solve (l h : Bool) (s : Stream) :=
  let ps := ready l h
  moves ps s.length s (scores ps s)

theorem solve_eq (l h : Bool) (s : Stream) : solve l h s = plan l h s := by
  simp only [solve,scores_eq,moves_eq,plan]

end Replay

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let l::h::xs := (line.trimAscii.toString.splitOn " ").map String.toNat!
      | throw (IO.userError "missing flags")
    let ds := Replay.solve (l == 1) (h == 1) xs
    IO.println (String.intercalate " " (ds.flatMap fun d =>
      [toString d.width,toString d.pick.tag,toString d.pick.fee]))
