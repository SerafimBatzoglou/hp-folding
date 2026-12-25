module

public import HP3D.SlideGain

/-! A product of any number of masks on distinct rows. Finite
expectation factorizes exactly. Every replacement of a window
mean by a sample rate costs at most 2/n. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

abbrev Probe := Ix × Test

namespace Probe
def row (p : Probe) := p.1.1
def mask (p : Probe) := oriented (odd (row p)) p.2
def price (r : Test → ℝ) (p : Probe) := r (mask p)

def obs (t : Sample) (p : Probe) (u : Fin t.span) :=
  indicator (mask p) t.a (t.s + base t.width (row p) p.1.2 + u.val)

def seen (t : Sample) (h : 6 ≤ t.n) (d : t.Shifts) (p : Probe) :=
  unitR ((t.sheet h d).lookup p.2 t.a t.s (row p) p.1.2)

def fit (t : Sample) (h : 6 ≤ t.n) (p : Probe) :=
  row p < 2*t.n ∧ (t.sheet h t.emptyShifts).band p.1.2 ∧ t.Good (mask p)

def prod (f : Probe → ℝ) (l : List Probe) := (l.map f).prod

@[simp] theorem prod_cons (f : Probe → ℝ) (p : Probe) (l : List Probe) :
    prod f (p::l) = f p * prod f l := by simp [prod]
@[simp] theorem prod_nil (f : Probe → ℝ) : prod f [] = 1 := rfl

variable {t : Sample} {h : 6 ≤ t.n} {p : Probe} {l : List Probe}

theorem read (d : t.Shifts) (k : row p < 2*t.n) :
    seen t h d p = obs t p (d ⟨row p,k⟩) := by
  rw [seen,lookup,Sample.read_eq h k]; rfl

theorem remove (e : ∀ p ∈ l, fit t h p) {j : Fin (2*t.n)}
    (w : j.val ∉ l.map row) (d : t.Shifts) (u : Fin t.span) :
    prod (seen t h (Function.update d j u)) l = prod (seen t h d) l := by
  unfold prod
  congr 1
  apply List.map_congr_left
  intro q b
  have k := (e q b).1
  have g : (⟨row q,k⟩ : Fin (2*t.n)) ≠ j := by
    intro f
    exact w (List.mem_map.mpr ⟨q,b,congrArg Fin.val f⟩)
  rw [read _ k,read _ k,Function.update_of_ne g]

theorem factor (e : ∀ p ∈ l, fit t h p) (v : (l.map row).Nodup) :
    expect (fun d => prod (seen t h d) l) = prod (fun p => expect (obs t p)) l := by
  let : Nonempty (Fin t.span) := ⟨⟨0,t.span_pos⟩⟩
  induction l with
  | nil => simp [expect.const]
  | cons p l ih =>
    rw [List.map_cons,List.nodup_cons] at v
    have k := (e p (by simp)).1
    have z : ∀ p ∈ l, fit t h p := fun q b => e q (List.mem_cons_of_mem _ b)
    simp only [prod_cons,read (p:=p) _ k]
    rw [expect.factor ⟨row p,k⟩ (obs t p) (fun d => prod (seen t h d) l)
      (remove z v.1),ih z v.2]

theorem prod_unit {f : Probe → ℝ} (b : ∀ p, 0 ≤ f p ∧ f p ≤ 1) (l : List Probe) :
    0 ≤ prod f l ∧ prod f l ≤ 1 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [prod_cons]
    exact ⟨mul_nonneg (b p).1 ih.1,(mul_le_of_le_one_left ih.1 (b p).2).trans ih.2⟩

theorem local_mean (t : Sample) (p : Probe) :
    expect (obs t p) = mean (mask p) t.a (t.s+base t.width (row p) p.1.2) t.span :=
  expect.bit _ _ _ _

theorem approx (e : ∀ p ∈ l, fit t h p) (v : (l.map row).Nodup) :
    |expect (fun d => prod (seen t h d) l) - prod (price t.overall) l| ≤
      (2*l.length)*(1/(t.n:ℝ)) := by
  rw [factor e v]
  clear v
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨k,b,g⟩ := e p (by simp)
    have u := prod_unit (f:=price t.overall) (fun _ => mean_bounds ..) l
    have x := t.rolling g _ (Sample.sample_fits h k b)
    have y := ih (fun q s => e q (List.mem_cons_of_mem _ s))
    rw [prod_cons,prod_cons,local_mean]
    change |mean (mask p) t.a (t.s+base t.width (row p) p.1.2) t.span -
      price t.overall p| ≤ _ at x
    have m := mean_bounds (mask p) t.a (t.s+base t.width (row p) p.1.2) t.span
    generalize mean (mask p) t.a (t.s+base t.width (row p) p.1.2) t.span = a at *
    generalize prod (fun q => expect (obs t q)) l = c at *
    generalize price t.overall p = d at *
    generalize prod (price t.overall) l = z at *
    rw [show a*c-d*z = a*(c-z)+(a-d)*z by ring]
    have f : |a*(c-z)| ≤ |c-z| := by
      rw [abs_mul,abs_of_nonneg m.1]; exact mul_le_of_le_one_left (abs_nonneg _) m.2
    have j : |(a-d)*z| ≤ |a-d| := by
      rw [abs_mul,abs_of_nonneg u.1]; exact mul_le_of_le_one_right (abs_nonneg _) u.2
    apply (abs_add_le ..).trans
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [f,j,x,y]

end Probe
end
end HP3D.Profile
