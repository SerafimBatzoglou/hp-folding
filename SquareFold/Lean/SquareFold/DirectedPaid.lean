module

public import SquareFold.DirectedHistory

/-! A fold paying the directed winner, including both cap losses.
The existential witness does not assert a machine time bound. -/
@[expose] public section
namespace SquareFold.Directed
open SquareHP Alignment
open Sites (Board)
open Drawing.Opening (loss)

variable {w : Word} {b : Board w} {x : Offer} {L : List Offer} {c : ℤ}

theorem History.extend (p : History b x c) (h : ∀ y ∈ x::L, Marks b y)
    (entry : (x::L).IsChain (Entry b.n)) (q : (x::L).IsChain (nested b.n))
    (r : ∀ y ∈ x::L, 0 < inner b.n y) :
    History b ((x::L).getLast (by simp)) (c+tally L Match.charge) := by
  induction L generalizing x c with
  | nil => simpa [tally] using p
  | cons y L ih =>
    obtain ⟨a,d⟩ := List.isChain_cons_cons.mp entry
    obtain ⟨e,g⟩ := List.isChain_cons_cons.mp q
    have u := p.next (h x (by simp)) (h y (by simp)) a e (r y (by simp))
    have z := ih u (fun m i => h m (List.mem_cons_of_mem _ i)) d g
      (fun m i => r m (List.mem_cons_of_mem _ i))
    rw [List.getLast_cons_cons,show tally (y::L) Match.charge=y.charge+tally L Match.charge
      from rfl,← add_assoc]
    exact z

theorem pay_list (a : Drawable b.n L) (h : ∀ m ∈ L, Marks b m) :
    ∃ f : Fold w, bill b.n L ≤ 2*(paid f b.sites:ℤ)+1 := by
  cases L with
  | nil => exact ⟨line w,by rw [bill]; omega⟩
  | cons x L =>
    have u := History.first (h x (by simp)) (a.shape x (by simp)) (a.clear x (by simp))
      (a.opening x (by simp))
    obtain ⟨f,v⟩ := (u.extend h a.chain a.order a.clear).finish
    refine ⟨f,?_⟩
    rw [bill,show tally (x::L) Match.charge=x.charge+tally L Match.charge from rfl]
    omega

theorem pay_winner (w : Word) (c : ℕ) :
    ∃ f : Fold w, bill (Sites.period w) (winningList w c) ≤
      2*(paid f (selected w c):ℤ)+1 := by
  obtain ⟨a,h⟩ := winningList_ok w c
  exact pay_list (b := Sites.board false (selected w c)) a (fun m i => marks_selected (h m i))

theorem winner_exists : ∃ draw : Candidate, PaysWinner draw :=
  ⟨fun w c => Classical.choose (pay_winner w c),
    fun w c _ => Classical.choose_spec (pay_winner w c)⟩

end SquareFold.Directed
