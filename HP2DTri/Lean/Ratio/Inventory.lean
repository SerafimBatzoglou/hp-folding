module
public import Ratio.Separate

/-! Executable validation of one transition in an exceptional walk.
Each move is in relative coordinates, as in the graph. -/
@[expose] public section
namespace Ratio

namespace Move
variable (m : Move)

def rays : Flag → Beams
  | .zero => []
  | .short => [Beam.point m.a]
  | .long => [⟨m.a,m.d⟩,⟨m.b,m.d⟩] ++
    (if m.a+m.d = m.b then [⟨corner m.b m.d,m.d⟩] else []) ++
    (if m.b+m.d = m.a then [⟨corner m.a m.d,m.d⟩] else [])

def allSites (k : Flag) := Beam.point m.q :: m.rays k

def testShape : Flag → Bool
  | .zero => decide (Adj 0 m.q)
  | .short => decide (Adj 0 m.a ∧ Adj m.a m.q)
  | .long => decide (Adj 0 m.a ∧ Adj m.a m.b ∧ Adj m.b m.q ∧ m.d ∈ dirs)

theorem shape_ok {k : Flag} (h : m.testShape k) : m.Shape k := by
  cases k <;> simp_all [Shape,testShape]

theorem area_bound {k : Flag} {x : Site} (h : m.area k x) : occupied (m.rays k) x := by
  cases k with
  | zero => contradiction
  | short => exact ⟨_,List.mem_cons_self,Beam.covers_point.mpr h⟩
  | long =>
    rcases h with h|h|⟨e,h⟩|⟨e,h⟩
    · exact ⟨⟨m.a,m.d⟩,by simp [rays],h⟩
    · exact ⟨⟨m.b,m.d⟩,by simp [rays],h⟩
    · exact ⟨⟨corner m.b m.d,m.d⟩,by simp [rays,e],h⟩
    · exact ⟨⟨corner m.a m.d,m.d⟩,by simp [rays,e],h⟩

theorem used_bound {k : Flag} {x : Site} (h : m.used k x) : occupied (m.allSites k) x := by
  rcases h with rfl|h
  · exact ⟨_,List.mem_cons_self,Beam.covers_point.mpr rfl⟩
  obtain ⟨u,g,b⟩ := m.area_bound h
  exact ⟨u,List.mem_cons_of_mem _ g,b⟩

end Move

structure Inventory where
  rays : Beams
  hs : Finset Site

namespace Inventory

def frame (a : Inventory) : Frame := ⟨occupied a.rays,a.hs⟩
def init (d : Site) : Inventory := ⟨[⟨0,d⟩],{0}⟩

theorem init_ok {d : Site} (h : d ∈ dirs) : (init d).frame.Start d where
  dir := h
  safe _ m := ⟨_,List.mem_cons_self,m⟩
  exactH _ m := Finset.mem_singleton.mp m

variable (a : Inventory)

def stop (d : Site) := decide (d ∈ dirs) && disjoint [⟨d,d⟩] a.rays

theorem stop_ok {d : Site} (h : a.stop d) : a.frame.Stop d := by
  simp only [stop,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1,fun x m b => disjoint_sound h.2 ⟨_,List.mem_cons_self,m⟩ b⟩

def next (k : Flag) (m : Move) : Inventory :=
  ⟨(m.allSites k ++ a.rays).map (Beam.slide m.q),insert 0 (a.hs.image (· - m.q))⟩

def ok (k : Flag) (m : Move) : Bool :=
  m.testShape k && disjoint [Beam.point m.q] (m.rays k) &&
    disjoint (m.allSites k) a.rays && decide (debit k ≤ hits a.hs m.q)

def credit (k : Flag) (m : Move) : ℕ := hits a.hs m.q - debit k

theorem step_ok {k : Flag} {m : Move} (h : a.ok k m) :
    a.frame.Step (a.next k m).frame k m (a.credit k m) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨shape,clear⟩,free⟩,score⟩ := h
  constructor
  · exact ⟨m.shape_ok shape,fun g => disjoint_sound clear
      ⟨_,List.mem_cons_self,Beam.covers_point.mpr rfl⟩ (m.area_bound g)⟩
  · exact fun _ g => disjoint_sound free (m.used_bound g)
  · intro x g
    obtain ⟨u,b,t⟩ := g
    exact occupied_shift ⟨u,List.mem_append_right _ b,t⟩ _
  · intro x g
    obtain ⟨u,b,t⟩ := m.used_bound g
    exact occupied_shift ⟨u,List.mem_append_left _ b,t⟩ _
  · intro x g
    rcases Finset.mem_insert.mp g with rfl|mem
    · exact .inl rfl
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp mem
    rw [add_sub_cancel]
    exact .inr hy
  · exact (Nat.sub_add_cancel score).le

end Inventory
end Ratio
