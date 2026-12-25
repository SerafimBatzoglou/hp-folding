module

public import HP3D.StripFlexCertified

/-! The seven linked strip certificates and the BURST payment imply the full polynomial-time approximation statement. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Train Burst

namespace Packed
open Burst.Lane HP3D.Wide

def Proved (q : Plan) :=
  ∃ (bank : Bank) (n : ℕ) (roots : List ℕ), initialOK bank ∧ complete bank ∧
    matchesAll bank n (bank 0) roots ∧ Span q bank 1 n

theorem Proved.cert {q : Plan} (p : Proved q) : Train.Certified q.cost := by
  obtain ⟨bank,n,roots,h,g,v,f⟩ := p
  exact certified h g v f

theorem invoice {i : ℕ} (e : (Affine.invoice i).d=200)
    (c : Train.Certified (Affine.invoice i).localCost) : Affine.Paid i :=
  verified_pays (c.verified (Affine.Invoice.local_charge e))

theorem finish (b : Affine.Paid 3) (s : Proved .steep) (p : Proved .plain)
    (f : Proved .five) (g : Proved .six) (h : Proved .seven)
    (j : Proved .nineteen) (k : Proved .twenty) : ThreeQuarters := by
  apply Compact.Scan.after_acdefg (s.cert.verified steep_charge) (p.cert.verified plain_charge)
  intro i l
  simp only [pending,mem_insert,mem_singleton] at l
  rcases l with rfl|rfl|rfl|rfl|rfl|rfl
  · exact b
  · exact invoice rfl f.cert
  · exact invoice rfl g.cert
  · exact invoice rfl h.cert
  · exact invoice rfl j.cert
  exact invoice rfl k.cert

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
