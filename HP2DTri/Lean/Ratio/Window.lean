module
public import Ratio.Inventory

/-! Finite checking of the forbidden region. The two extreme occupancy
labels represent whole half-lines. H positions always remain exact. -/
@[expose] public section
namespace Ratio

structure Window where
  right : ℤ
  label : Site → Bool
  known : Finset Site

namespace Window

def clip (y : ℤ) := max (-2) (min 2 y)

def blocked (s : Window) (p : Site) : Bool :=
  decide (p.1 < s.right-2) || (decide (p.1 ≤ s.right) && s.label (p.1,clip p.2))

def frame (s : Window) : Frame := ⟨fun p => s.blocked p,s.known⟩

def same (p q : Site) := p.1 = q.1 ∧ clip p.2 = clip q.2

theorem equal (s : Window) {p q : Site} (h : same p q) :
    s.blocked p = s.blocked q := by simp only [blocked,h.1,h.2]

def rows : List ℤ := [-3,-2,-1,0,1,2,3]

theorem rows_all {y : ℤ} (h : -3 ≤ y) (g : y ≤ 3) : y ∈ rows := by
  simp [rows]
  omega

def cols (s : Window) := [s.right-2,s.right-1,s.right]

theorem cols_all {x : ℤ} {s : Window} (h : s.right-2 ≤ x) (g : x ≤ s.right) :
    x ∈ s.cols := by
  simp [cols]
  omega

def preserves (s t : Window) (q : Site) : Bool :=
  decide (-1 ≤ q.2 ∧ q.2 ≤ 1 ∧ s.right ≤ t.right + q.1) &&
  s.cols.all fun x => rows.all fun y => !(s.blocked (x,y)) || t.blocked ((x,y)-q)

theorem preserves_ok {s t : Window} {q : Site} (h : s.preserves t q)
    (p : Site) (hp : s.frame.blocked p) : t.frame.blocked (p-q) := by
  obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp h
  simp only [decide_eq_true_eq] at b
  have old : s.blocked p = true := hp
  change t.blocked (p-q) = true
  by_cases l : p.1 < s.right-2
  · have lt : (p-q).1 < t.right-2 := by simp only [Prod.fst_sub]; omega
    simp only [blocked,lt,decide_true,Bool.true_or]
  have r : p.1 ≤ s.right := by
    by_contra a
    simp [blocked,l,a] at old
  let y := max (-3) (min 3 p.2)
  let p' := (p.1,y)
  have eq : same p p' := ⟨rfl,by dsimp [clip,p',y]; omega⟩
  have eq' : same (p-q) (p'-q) := ⟨rfl,by dsimp [clip,p',y]; omega⟩
  have test := List.all_eq_true.mp (List.all_eq_true.mp c p.1
    (cols_all (by omega) r)) y (rows_all (by unfold y; omega) (by unfold y; omega))
  rw [s.equal eq] at old
  rw [t.equal eq']
  rw [show s.blocked (p.1,y) from old] at test
  exact test

def vertical (b : Beam) := b.d = (0,1) ∨ b.d = (0,-1) ∨ b.d = 0

instance (b : Beam) : Decidable (vertical b) := by unfold vertical; infer_instance

def samples (b : Beam) := (List.range 6).map fun n => b.a + n • b.d

theorem sample_late {b : Beam} (h : vertical b) (a : -2 ≤ b.a.2 ∧ b.a.2 ≤ 2)
    {q : Site} (hq : -1 ≤ q.2 ∧ q.2 ≤ 1) (n : ℕ) :
    same (b.a + n • b.d - q) (b.a + (min n 5) • b.d - q) := by
  by_cases e : n ≤ 5
  · rw [min_eq_left e]
    exact ⟨rfl,rfl⟩
  rw [min_eq_right (by omega)]
  rcases h with dir|dir|dir <;>
    simp [same,clip,dir] <;> omega

def testBeam (s t : Window) (q : Site) (b : Beam) : Bool :=
  decide (vertical b ∧ -2 ≤ b.a.2 ∧ b.a.2 ≤ 2) &&
    (samples b).all fun x => !(s.blocked x) && t.blocked (x-q)

theorem testBeam_ok {s t : Window} {q : Site} {b : Beam} (h : s.testBeam t q b)
    (hq : -1 ≤ q.2 ∧ q.2 ≤ 1) {p : Site} (hp : b.covers p) :
    ¬ s.frame.blocked p ∧ t.frame.blocked (p-q) := by
  obtain ⟨n,rfl⟩ := hp
  obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨v,e⟩ := of_decide_eq_true a
  have mem : b.a + (min n 5) • b.d ∈ samples b :=
    List.mem_map.mpr ⟨min n 5,List.mem_range.mpr (by omega),rfl⟩
  have ok := List.all_eq_true.mp c _ mem
  have e₁ := sample_late v e (q := 0) (by decide) n
  simp only [sub_zero] at e₁
  have e₂ := sample_late v e hq n
  simp only [frame,s.equal e₁,t.equal e₂]
  simpa using ok

end Window
end Ratio
