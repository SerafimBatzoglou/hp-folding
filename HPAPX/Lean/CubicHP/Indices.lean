module

public import CubicHP.LocalDecoder

/-! A direct algorithm for the first and return indices of a supply
    level. Count the adjacent inactive entries of the logical plan. -/
@[expose] public section
namespace CubicHP

def idleGate (a : Gate) := !a.hit

def leftRun (gs : List Gate) (i : ℕ) := ((gs.take i).reverse.takeWhile idleGate).length
def rightRun (gs : List Gate) (i : ℕ) := ((gs.drop i).takeWhile idleGate).length

def firstVisit (gs : List Gate) (i : ℕ) := 3*i-2*leftRun gs i
def returnVisit (gs : List Gate) (i : ℕ) := firstVisit gs i + 2*rightRun gs i + 1

theorem leftRun_succ (gs : List Gate) (i : ℕ) : leftRun gs (i+1) ≤ leftRun gs i + 1 := by
  rw [leftRun,leftRun,List.take_add_one,List.reverse_append]
  cases gs[i]? with
  | none => simp
  | some a =>
    simp only [Option.toList_some,List.reverse_singleton,List.singleton_append,List.takeWhile_cons]
    split <;> simp

theorem leftRun_le (gs : List Gate) (i : ℕ) : leftRun gs i ≤ i := by
  induction i with
  | zero => simp [leftRun]
  | succ i ih => exact (leftRun_succ gs i).trans (Nat.succ_le_succ ih)

theorem firstVisit_mono (gs : List Gate) : StrictMono (firstVisit gs) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := leftRun_le gs i
  have := leftRun_succ gs i
  unfold firstVisit
  omega

variable {gs : List Gate} {ds : List ℕ} {B i : ℕ}

def AfterHit (before : List Gate) := before = [] ∨ ∃ u, before = u ++ [trigger]

theorem Layout.exactRow (h : Layout B gs ds) (hi : i ≤ gs.length) :
    ∃ z : Row B gs ds, z.level = i ∧ AfterHit z.s.before := by
  induction h generalizing i with
  | @last l p sz =>
    rw [inactive_length] at hi
    exact ⟨⟨⟨[],[],l,[],[],by simp,by simp,rfl,p,sz,rfl,.inl rfl,.inl ⟨rfl,rfl⟩⟩,i,hi⟩,
      zero_add _,.inl rfl⟩
  | @more l r t p sz tail ih =>
    by_cases le : i ≤ l.length
    · exact ⟨⟨⟨[],[],l,trigger::t,2::r,by simp,by simp,rfl,p,sz,rfl,.inl rfl,
        .inr ⟨_,_,rfl,rfl,tail⟩⟩,i,le⟩,zero_add _,.inl rfl⟩
    rw [List.length_append,inactive_length,List.length_cons] at hi
    obtain ⟨z,e,post⟩ := ih (i := i-l.length-1) (by omega)
    refine ⟨⟨z.s.prepend l p,z.a,z.le⟩,?_,.inr ?_⟩
    · simp only [Row.level,Sheet.prepend,List.length_append,List.length_cons,inactive_length] at *
      omega
    · rcases post with eq|⟨u,eq⟩
      · exact ⟨inactive l,by simp [Sheet.prepend,eq]⟩
      · exact ⟨inactive l ++ trigger::u,by simp [Sheet.prepend,eq]⟩

end CubicHP
