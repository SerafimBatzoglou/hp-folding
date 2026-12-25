module
public import Ratio.Window

/-! Soundness of a local Boolean checker, independent of the generator's
packing of the two masks or its particular choice of rows to forget. -/
@[expose] public section
namespace Ratio.Window

def test (s t : Window) (k : Flag) (m : Move) (v : ℕ) : Bool :=
  m.testShape k && disjoint [Beam.point m.q] (m.rays k) &&
    s.preserves t m.q && (m.allSites k).all (s.testBeam t m.q) &&
    decide (∀ x ∈ t.known, x = 0 ∨ m.q + x ∈ s.known) &&
    decide (v + debit k ≤ hits s.known m.q)

theorem test_ok {s t : Window} {k : Flag} {m : Move} {v : ℕ}
    (h : s.test t k m v) : s.frame.Step t.frame k m v := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨form,sep⟩,old⟩,ok⟩,known⟩,pay⟩ := h
  have range := of_decide_eq_true (Bool.and_eq_true_iff.mp old).1
  have check (x : Site) (mem : m.used k x) :
      ¬s.frame.blocked x ∧ t.frame.blocked (x-m.q) := by
    obtain ⟨b,mb,c⟩ := m.used_bound mem
    exact testBeam_ok (List.all_eq_true.mp ok b mb) ⟨range.1,range.2.1⟩ c
  refine ⟨⟨m.shape_ok form,?_⟩,fun x a => (check x a).1,preserves_ok old,
    fun x a => (check x a).2,known,pay⟩
  exact fun g => disjoint_sound sep ⟨_,List.mem_cons_self,Beam.covers_point.mpr rfl⟩
    (m.area_bound g)

def initialOK (s : Window) :=
  decide (s.right = 0 ∧ ∀ x ∈ s.known, x = 0) &&
    s.blocked 0 && s.blocked (-1,0) && s.blocked (-2,0)

theorem initial_ok {s : Window} (h : s.initialOK) : s.frame.Start (-1,0) := by
  simp only [initialOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨zero,known⟩,x⟩,y⟩,z⟩ := h
  refine ⟨by decide,?_,known⟩
  rintro _ ⟨n,rfl⟩
  match n with
  | 0 => exact x
  | 1 => exact y
  | 2 => exact z
  | n+3 =>
    change s.blocked _ = true
    simp [blocked,zero]
    omega

def finalOK (s : Window) :=
  decide (s.right ≤ 2) && !(s.blocked (1,0)) && !(s.blocked (2,0))

theorem final_ok {s : Window} (h : s.finalOK) : s.frame.Stop (1,0) := by
  simp only [finalOK,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
  obtain ⟨⟨right,x⟩,y⟩ := h
  refine ⟨by decide,?_⟩
  rintro _ ⟨n,rfl⟩
  match n with
  | 0 => exact Bool.eq_false_iff.mp x
  | 1 => exact Bool.eq_false_iff.mp y
  | n+2 =>
    change ¬s.blocked _ = true
    simp [blocked]
    omega

end Ratio.Window
