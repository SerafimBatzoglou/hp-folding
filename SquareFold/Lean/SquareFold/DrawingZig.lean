module

public import SquareFold.DrawingClaims

/-! Each slide has one cross-arm claim plus two optional same-arm
claims. The near ends used for the latter must be on long gaps. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung

variable {f : ℕ} {d e R : ℤ} {s t : Replay.Ends} {M : ℤ → Prop}

theorem marked_right (a : Marked s d M) (b : Marked t e (fun i => M (R-i)))
    (room : d+e < R) (hf : flat f) (u : east f) (v : s.short ∨ west f) :
    Produces f (if t.short then 2 else 0) d e R M (2*(2+s.back+t.front)) := by
  have hd := a.len
  have he := b.len
  have ed := a.ev
  have ee := b.ev
  have bf : flat (if t.short then 2 else 0) := by unfold flat; split <;> decide
  let l := slideRight d e hd he ed ee
  let z := horizontal hf bf l (by
    intro p
    rcases v with q|q
    · have := a.short.mp q
      omega
    exact q) (fun _ => u) (by unfold west; split <;> omega)
    (by split <;> intro q; exact b.short.mp ‹_›; unfold east at q; omega)
  have cross : Bit 1 (z.Earn R M (d,R-0)) := by
    refine Or.inr ⟨rfl,z.across room (by omega) le_rfl le_rfl (by omega)
      (by omega) (by omega) a.finish b.start ?_⟩
    exact bonus_right l
  have x : Bit s.back (z.Earn R M (0,d-1)) := by
    apply a.back.map
    rintro ⟨h,m⟩
    apply z.onA room
    refine ⟨le_rfl,by omega,by omega,a.start,m,?_⟩
    change Adj (bend (d/2-1) 0) (bend (d/2-1) (d-1))
    rw [bend,ite_eq_left (by omega),bend,ite_eq_right (by omega),Fan.adj_iff]
    omega
  have y : Bit t.front (z.Earn R M (R-e,R-1)) := by
    apply b.front.map
    rintro ⟨h,m⟩
    apply z.onB room
    refine ⟨by decide,le_rfl,by omega,m,b.finish,?_⟩
    apply reflect_step
    change Adj (bend (e/2) 1) (bend (e/2) e)
    rw [bend,ite_eq_left (by omega),bend,ite_eq_right (by omega),Fan.adj_iff]
    omega
  exact bonuses z hf bf room (by omega) a.finish b.finish cross x y
    (by simp; omega) (by simp; omega) (by simp; omega)
    (by simp; omega) (by simp; omega) (by simp; omega)

theorem marked_left (a : Marked s d M) (b : Marked t e (fun i => M (R-i)))
    (room : d+e < R) (hf : flat f) (u : west f) (v : t.short ∨ east f) :
    Produces f (if s.short then 1 else 0) d e R M (2*(2+t.back+s.front)) := by
  have eq : (fun i => M (R-(R-i))) = M := by
    funext i
    rw [show R-(R-i)=i by omega]
  have c : Marked s d (fun i => M (R-(R-i))) := by rwa [eq]
  have h : f=1 ∨ f=3 := by unfold flat at hf; unfold west at u; omega
  have p := marked_right (f := Replay.flip f) b c (by omega)
    (by rcases h with rfl|rfl <;> unfold flat <;> decide)
    (by rcases h with rfl|rfl <;> decide)
    (v.imp_right (by rcases h with rfl|rfl <;> decide))
  have q := p.flip
  rwa [flip_twice,eq,show Replay.flip (if s.short then 2 else 0) =
    (if s.short then 1 else 0) by split <;> rfl] at q

end SquareFold.Drawing
