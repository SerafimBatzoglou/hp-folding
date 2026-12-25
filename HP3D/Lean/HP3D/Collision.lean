module

public import HP3D.Flags

/-! Two outward ends force one of their ridges to stop. In either
case the receiving record and distance identify a flag on the line. -/
@[expose] public section
namespace HP3D.Upper
open FccHP Finset Function

variable {B : Finset Site} {x p d : Site}

theorem trace_or_stop (a : x ∈ B) (e : white B x = crown p)
    (dir : d ∈ dirs) (avoid : d ∉ crown p) (n : ℕ) :
    (x + n • d ∈ B ∧ white B (x + n • d) = crown p) ∨
    ∃ i < n, let w := x + (i+1) • d
             w ∈ B ∧ white B w ≠ crown p ∧ Trio.incoming (white B w) d (crown p) := by
  induction n with
  | zero => left; simpa using And.intro a e
  | succ n ih =>
    rcases ih with ⟨h,t⟩|⟨i,hi,c⟩
    · have k : d ∉ white B (x+n • d) := by rw [t]; exact avoid
      have w := white_next dir k
      have r := compatible h k
      rw [t] at r
      rw [succ_nsmul,← add_assoc]
      by_cases q : white B (x+n • d+d) = crown p
      · exact .inl ⟨w,q⟩
      exact .inr ⟨n,lt_add_one _,by simpa only [succ_nsmul,← add_assoc] using And.intro w (And.intro q r)⟩
    exact .inr ⟨i,by omega,c⟩

def reference (i : ℕ) (z : Flag) : Flag :=
  (z.1 - (i+1) • (z.2.q-z.2.r),z.2)

theorem repeated (B : Finset Site) (n : ℕ) (x : Site) (t : Trio) :
    (planes B).move^[n] (x,t) = (x+n • t.step,t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',ih,succ_nsmul,← add_assoc]
    rfl

theorem stop_pays (B : Finset Site) :
    (planes B).Pays (flags B Trio.slot) reference := by
  intro n y h
  obtain ⟨⟨x,t⟩,a,rfl⟩ := (planes B).source (mem_inter.mp h).1
  obtain ⟨hx,ht,f⟩ := mem_flags.mp a
  have c := Trio.correct t ht
  rw [repeated] at h ⊢
  obtain ⟨hy,_,g⟩ := mem_flags.mp (mem_inter.mp h).2
  change white B x = crown t.p at f
  change white B (x+n • t.step) = crown t.q at g
  rcases trace_or_stop hx f c.railP.1 c.railP.2 n with ⟨_,P⟩|⟨i,hi,w,p,q⟩
  · rcases trace_or_stop hy g c.railQ.1 c.railQ.2 n with ⟨_,Q⟩|⟨i,hi,w,p,q⟩
    · have meet : x+n • t.step+n • (t.p-t.r) = x+n • (t.q-t.r) := by
        rw [add_assoc,← smul_add,Trio.step,sub_add_sub_cancel]
      rw [meet,P] at Q
      exact (c.distinct Q).elim
    refine ⟨i,hi,(x+n • t.step+(i+1) • (t.p-t.r),t),mem_flags.mpr ⟨w,ht,.inr ⟨p,q⟩⟩,
      i+1,hi,?_⟩
    simp only [reference,repeated,Prod.mk.injEq,and_true]
    simp only [Trio.step,smul_sub]
    abel
  refine ⟨i,hi,(x+(i+1) • (t.q-t.r),t),mem_flags.mpr ⟨w,ht,.inl ⟨p,q⟩⟩,n,le_rfl,?_⟩
  simp only [reference,repeated,add_sub_cancel_right]

theorem ray_bound (B : Finset Site) :
    11 * (flags B (fun t o => o = crown t.p)).card ≤
      (flags B Trio.keeps).card + 9*(flags B Trio.endAt).card + 45*(flags B Trio.slot).card := by
  have a := (planes B).eleven _ _ (stop_pays B)
  exact a.trans (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (end_count B)) _) _)

end HP3D.Upper
