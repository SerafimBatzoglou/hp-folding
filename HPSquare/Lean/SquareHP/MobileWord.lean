module

public import SquareHP.ArmClock

/-! A direct statement in terms of five time-indexed lattice walks.
    Adjacencies are asserted at actual H indices of the generated
    word. Injectivity and unit steps include every P as well. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Draw
variable (A : Instance)

def mobileBegin (r : ℕ) := A.plan.timer 10 r (A.s.guards/2)
def mobileEnd (r : ℕ) := A.plan.timer 10 r (A.plan.finish 10)
def onMobile (r t : ℕ) := r ≤ 4 ∧ A.mobileBegin r ≤ t ∧ t ≤ A.mobileEnd r

theorem mobile_clock {r : ℕ} (h : r ≤ 4) (x : HPos A.word)
    (l : A.plan.program.lineNo x = 10+r) (b : A.s.InBody 10 (A.plan.program.loc x)) :
    A.onMobile r (A.plan.program.armClock x) := by
  obtain ⟨u,v⟩ := (A.plan.in_body_iff Size.Plan.mobileBlock _).mp b
  rw [A.plan.printed_tick Size.Plan.mobileBlock h x l]
  have m := (A.plan.timer_mono 10 r).monotone
  exact ⟨h,m u,m v⟩

theorem mobile_rank {r k : ℕ} (h : r ≤ 4) (b : A.s.InBody 10 k) :
    ∃! x : HPos A.word, A.plan.program.lineNo x = 10+r ∧ A.plan.program.loc x = k ∧
      A.onMobile r (A.plan.program.armClock x) := by
  obtain ⟨t,q⟩ := Size.Program.row_exists (show 10+r ≤ 20 by omega)
  have u : k < A.s.width (Size.row t.val) := by
    rw [q,Size.Plan.mobileBlock.width A.s (10+r) (by omega) (by omega)]
    exact b.2.trans_le (Nat.sub_le _ _)
  let m : Size.Mark A.s := ⟨t,⟨k,u⟩⟩
  let x := m.site A.plan.program.schedule.tape
  have l : A.plan.program.lineNo x = 10+r := by
    exact (congrArg (fun z : Fin 21 => Size.row z.val) (A.plan.program.arm_site m)).trans q
  have w : A.plan.program.loc x = k := A.plan.program.loc_site m
  refine ⟨x,⟨l,w,A.mobile_clock h x l (w.symm ▸ b)⟩,?_⟩
  rintro y ⟨a,d,_⟩
  exact A.plan.program.loc_inj (a.trans l.symm) (d.trans w.symm)

namespace Assignment
variable {A} (P : A.Assignment)

theorem mobile_walks :
    ∃ f : ℕ → ℕ → Site,
      (∀ r, r ≤ 4 → f r (A.mobileBegin r) = eastPort 0 A.portY r ∧
        f r (A.mobileEnd r) = eastPort A.mobileW A.portY r) ∧
      (∀ r t, A.onMobile r t → A.mobileRoom r (f r t)) ∧
      (∀ r t, A.onMobile r t → t < A.mobileEnd r → Adj (f r t) (f r (t+1))) ∧
      (∀ r t s u, A.onMobile r t → A.onMobile s u → f r t = f s u → r = s ∧ t = u) ∧
      ∀ r, r < 4 → ∀ x y : HPos A.word,
        A.plan.program.lineNo x = 10+r → A.plan.program.lineNo y = 10+(r+1) →
        A.plan.program.loc x = A.plan.program.loc y →
        A.s.InBody 10 (A.plan.program.loc x) → A.plan.program.loc x ∉ P.sacrificed →
        Adj (f r (A.plan.program.armClock x)) (f (r+1) (A.plan.program.armClock y)) := by
  obtain ⟨S,m⟩ := P.mobile
  obtain ⟨ord,v,h,p,a⟩ := m.read
  have each := h.lane
  unfold Reads at each
  choose! f e step inj room using each
  refine ⟨f,?_,?_,?_,?_,?_⟩
  · intro r i
    exact ⟨(e r i _ le_rfl ord).trans (p r i).1,(e r i _ ord le_rfl).trans (p r i).2⟩
  · rintro r t ⟨i,l,u⟩
    exact m.room r i _ (room r i t l u)
  · rintro r t ⟨i,l,_⟩ u
    exact step r i t l u
  · rintro r t s u ⟨i,l,b⟩ ⟨j,q,k⟩ eq
    obtain rfl := h.exclusive r i s j _ (room r i t l b) (eq.symm ▸ room s j u q k)
    refine ⟨rfl,?_⟩
    rcases lt_trichotomy t u with w|w|w
    · exact (inj r i t u l w k eq).elim
    · exact w
    exact (inj r i u t q w b eq.symm).elim
  intro r i x y u w same b good
  obtain ⟨l,t⟩ := (A.plan.in_body_iff Size.Plan.mobileBlock _).mp b
  rw [A.plan.printed_tick Size.Plan.mobileBlock i.le x u,
    A.plan.printed_tick Size.Plan.mobileBlock i y w,← same,e r i.le _ l t,e (r+1) i _ l t]
  exact a _ l t good r i

end Assignment
end SquareHP.Rails.Instance
