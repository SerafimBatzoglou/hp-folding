module

public import CubicHP.Rectangle

/-! A uniform rectangle with its secondary supply spread over e more
sites. Pay for each extra omitted site and start after any optimum. -/
@[expose] public section
namespace CubicHP.Ratio.LocalPlan.Rect

variable {r : Row} {b : Fin 2} {flag : Bool} {k : Kind}
  {s t x j q h u y d n e : ℕ}

theorem terminal_from {a : Action} (ph : s < 4) (pos : x ≤ u)
    (l : a.Legal r u ((s+(u-x))%4)) :
    a.gain r u ≤ best r x s (u-x+a.width) := by
  have z : x+(u-x) = u := by omega
  have b : Allowed r (x+(u-x)) ((s+emitted (straight (u-x)))%4) a.width [a] := by
    rw [z,straight_size]
    exact ⟨l,le_rfl,show a.width-a.width = 0 by omega⟩
  obtain ⟨v,w⟩ := (straight_ok r x s (u-x)).append b ph
  have p := (dominates v).weaken
  rw [w,z,value,value] at p
  unfold best
  omega

/-- The last actual branch start is j and its first reserve is
j+1-kept. Its final target is at j+q. -/
theorem place (ph : s < 4) (room : x+k.kept ≤ j+1) (height : 0 < h) (use : h ≤ q)
    (last : 0 < r.y (j+q)) (fits : k.fits r j ((s+(j-x))%4) q h)
    (gain : t+3*q < k.gross h) : t < best r x s (j+q+1-x) := by
  let u := j+1-k.kept
  have a := k.bounds
  have pos : x ≤ u := by unfold u; omega
  let act := Action.branch k q h
  have ok : act.Legal r u ((s+(u-x))%4) := by
    simp only [act,Action.Legal,show u+(k.kept-1) = j by unfold u; omega,
      show ((s+(u-x))%4+(k.kept-1))%4 = (s+(j-x))%4 by unfold u; omega]
    exact ⟨height,use,last,by omega,fits⟩
  have m := terminal_from ph pos ok
  rw [show u-x+act.width = j+q+1-x by simp only [act,Action.width,u]; omega] at m
  simp only [act,Action.gain] at m
  omega

theorem fit_spread (a : Short r b flag) (endAt : j+q+e < r.len) (height : h ≤ q)
    (pattern : Pattern d q h y k)
    (targets : r.mass (j+q) + y < r.mass (j+q+e+1))
    (pay : 3*(q+e) < k.gross h) : k.fits r j d (q+e) h := by
  have room (m : ℕ) (l : m ≤ q) : r.mass (j+m) + (y+1) ≤ r.mass (j+1+(q+e)) := by
    have := a.mono (show j+m ≤ j+q by omega) (by omega)
    rw [show j+1+(q+e) = j+q+e+1 by omega]
    omega
  cases k <;> simp only [Pattern] at pattern
  · have := room _ height
    unfold Kind.fits
    exact ⟨pattern.1,by omega⟩
  · have := room 2 (by omega)
    simp only [Kind.fits,Kind.gross] at pay ⊢
    omega
  · have := room 3 (by omega)
    simp only [Kind.fits,Kind.gross] at pay ⊢
    omega
  · have := room _ height
    simp only [Kind.fits,Kind.gross] at pay ⊢
    omega
  · have := room (h+2) pattern.2.1
    unfold Kind.fits
    omega

/-- A nonempty final target at n. The early supply ends at d, so
n-d is the number of extra omissions. -/
theorem exceed (a : Short r b flag) (ph : s < 4) (e : d ≤ n) (l : n < r.len)
    (last : 0 < r.y n) (room : x + sites (t+3*(n-d)) ≤ d)
    (targets : r.mass d + supply (t+3*(n-d)) < r.mass (n+1)) :
    t < best r x s (n+1-x) := by
  let budget := t+3*(n-d)
  obtain ⟨z,q,h,k,bid⟩ := exists_bid (s+(d-sites budget-x)) budget
  obtain ⟨res,eq,pos,early,kind,value⟩ := bid
  change x + sites budget ≤ d at room
  have j : d-q+q = d := by omega
  have g : t+3*(q+(n-d)) < k.gross h := by unfold budget at value; omega
  have fits := fit_spread (j := d-q) (e := n-d) a (by omega) early kind
    (by rw [j,Nat.add_sub_of_le e]; exact targets) (by omega)
  rw [show (s+(d-sites budget-x)+z)%4 = (s+(d-q-x))%4 by omega] at fits
  have y := place (x := x) (k := k) (q := q+(n-d)) (j := d-q) ph (by omega) pos (by omega)
    (by rw [show d-q+(q+(n-d)) = n by omega]; exact last) fits g
  rwa [show d-q+(q+(n-d)) = n by omega] at y

end CubicHP.Ratio.LocalPlan.Rect
