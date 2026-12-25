module

public import FccHP.SplitWiring

/-! An equality fails in exactly one orientation when its endpoints differ. -/
@[expose] public section
namespace FccHP.Clause.Split
variable {v l D : ℕ} {F : Formula v l} {x y : Occ l}
  {W : Wiring l D} {a : Fin v → Bool} {u : Occ l → Bool}

variable {b : Assignment (l*3)} {k : Fin l} {e : Port l D} {t : Bool}

@[simp] theorem original_name (F : Formula v l) (W : Wiring l D) (k : Fin l) (d : Fin 3) :
    (build F W).name (original D k,d) = var (k,d) := by
  simp [build,original,read]

@[simp] theorem original_sign (F : Formula v l) (W : Wiring l D) (k : Fin l) (d : Fin 3) :
    (build F W).sign (original D k,d) = F.sign (k,d) := by
  simp [build,original,read]

@[simp] theorem link_name (F : Formula v l) (W : Wiring l D) (e : Port l D) (t : Bool) (d : Fin 3) :
    (build F W).name (link e t,d) = var (if d = 0 then e.1 else (W e).1) := by
  by_cases h : d = 0 <;> simp [build,link,read,h]

@[simp] theorem link_sign (F : Formula v l) (W : Wiring l D) (e : Port l D) (t : Bool) (d : Fin 3) :
    (build F W).sign (link e t,d) = (if d = 0 then !t else t) := by
  by_cases h : d = 0 <;> simp [build,link,read,h]

theorem good_original : Good (build F W) b (original D k) ↔
    ∃ d : Fin 3, pull l b (k,d) = F.sign (k,d) := by simp [Good,pull]

theorem good_link : Good (build F W) b (link e t) ↔
    pull l b e.1 = (!t) ∨ pull l b (W e).1 = t := by
  constructor
  · rintro ⟨d,h⟩
    rw [link_name,link_sign] at h
    by_cases a : d = 0
    · left; simpa [a,pull] using h
    right; simpa [a,pull] using h
  rintro (h | h)
  · exact ⟨0,by simpa [pull] using h⟩
  exact ⟨1,by simpa [pull] using h⟩

theorem satisfiable (locality : Local F W) (s : Satisfiable F) : Satisfiable (build F W) := by
  obtain ⟨a,ok⟩ := s
  refine ⟨push (fun x => a (F.name x)),fun k => ?_⟩
  rcases cases_clause k with ⟨j,rfl⟩ | ⟨e,t,rfl⟩
  · rw [good_original,pull_push]
    exact ok j
  rw [good_link,pull_push]
  simp only [locality e]
  cases t <;> cases a (F.name e.1) <;> decide

end FccHP.Clause.Split
