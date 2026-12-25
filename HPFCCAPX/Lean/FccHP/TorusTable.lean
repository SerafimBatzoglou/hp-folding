module

public import FccHP.TorusNumber

/-! Read the arc at an edge index. A rim arc is specified without
choosing an incident triple, and each such triple gives the same arc. -/
@[expose] public section
namespace FccHP.Torus
variable {p q u v x y z : Point} {s t : Side}
variable {n m : ℕ} {M : Scheme n m} {i j : Fin m}
  {a b c : Node n m} {e : Arc n m}
variable {F H : Face n m}

def Full (M : Scheme n m) := ∀ (r : Side) (v : Fin n), ∃ i, M i r = v

def outside (m : ℕ) (r : Side) (v : Fin n) (b : Bool) (d : Side) : Arc n m :=
  let w := slot r d b
  Prod.map (fun x => (x,Sum.inr v)) (fun x => (x,Sum.inr v)) (dart w.1 w.2)

def readArc (M : Scheme n m) (d : Side) : Key n m → Arc n m
  | .inl (i,k) => inside M i (anchor k) d
  | .inr (r,v,b) => outside m r v b d

def row (M : Scheme n m) (d : Side) (k : Fin (count n m)) :=
  readArc M d ((number n m).symm k)

theorem outside_eq (M : Scheme n m) (i : Fin m) (r d : Side) (f : Bool) :
    outside m r (M i r) f d = arc M i (slot r d f).1 (slot r d f).2 := by
  obtain ⟨a,l,_⟩ := slot_facts r d f
  obtain ⟨x,y⟩ := (shared_iff a.1 _).mpr a
  unfold sitePart at l
  have t := (part_eq x y).symm.trans l
  simp [outside,arc,Prod.ext_iff,tag,x,y,l,t]

theorem outside_inj {r r' d : Side} {v w : Fin n} {f h : Bool}
    (e : outside m r v f d = outside m r' w h d) : r = r' ∧ v = w ∧ f = h := by
  have a : dart (slot r d f).1 (slot r d f).2 = dart (slot r' d h).1 (slot r' d h).2 :=
    congrArg (fun e : Arc n m => (e.1.1,e.2.1)) e
  have eq : slot r d f = slot r' d h := Prod.ext (dart_inj a).1 (dart_inj a).2
  have p := (slot_facts r d f).2.1
  rw [eq,(slot_facts r' d h).2.1] at p
  subst r'
  have y : (Sum.inr v : Fin m ⊕ Fin n) = .inr w := congrArg (fun a : Arc n m => a.1.2) e
  exact ⟨rfl,Sum.inr.inj y,slot_inj eq⟩

theorem inside_inj {k l : Fin 315} (e : inside M i (anchor k) s = inside M j (anchor l) s) :
    i = j ∧ k = l := by
  have w := (inside_spec M i (anchor k) s).1
  obtain ⟨u,r⟩ := mem_upper.mp w
  have b := (inside_spec M j (anchor l) s).1
  rw [← e,r,in_upper,across_opposite] at b
  obtain ⟨h,a⟩ := b
  have d := opposite_alive (anchor_up k) u
  have c : up (across (opposite (anchor k) u) u) := by rw [across_opposite];exact anchor_up k
  exact ⟨arc_private d c a,anchor_inj h⟩

theorem inside_outside (full : Full M) (i : Fin m) (k : Fin 315) (r : Side) (v : Fin n)
    (f : Bool) (d : Side) : inside M i (anchor k) d ≠ outside m r v f d := by
  intro h
  obtain ⟨j,rfl⟩ := full r v
  rw [outside_eq] at h
  have l := (inside_spec M i (anchor k) d).1
  rw [h,in_upper] at l
  exact (slot_facts r d f).1.2 (l.1.symm ▸ anchor_up k)

theorem row_inj (full : Full M) (d : Side) : Function.Injective (row M d) := by
  suffices h : Function.Injective (readArc M d) from h.comp (number n m).symm.injective
  rintro (⟨i,k⟩|⟨r,v,f⟩) (⟨j,l⟩|⟨r',v',f'⟩) e <;> simp only [readArc] at e
  · obtain ⟨rfl,rfl⟩ := inside_inj e
    rfl
  · exact (inside_outside full _ _ _ _ _ _ e).elim
  · exact (inside_outside full _ _ _ _ _ _ e.symm).elim
  · obtain ⟨rfl,rfl,rfl⟩ := outside_inj e
    rfl

end FccHP.Torus
