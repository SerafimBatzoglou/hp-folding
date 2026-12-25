module

public import HP3D.CompactScanTable
public import HP3D.CompactVertexGCredit

/-! Six tables with their signed interactions and coordinate-pair price comparisons checked. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Scan

def tableA : Table 11 :=
  ⟨VertexAPrice.grid,VertexAPrice.loss,VertexACredit.B,VertexACredit.C,
   by decide,VertexAPrice.checked,VertexACredit.checked⟩

def tableC : Table 10 :=
  ⟨VertexCPrice.grid,VertexCPrice.loss,VertexCCredit.B,VertexCCredit.C,
   by decide,VertexCPrice.checked,VertexCCredit.checked⟩

def tableD : Table 10 :=
  ⟨VertexDPrice.grid,VertexDPrice.loss,VertexDCredit.B,VertexDCredit.C,
   by decide,VertexDPrice.checked,VertexDCredit.checked⟩

def tableE : Table 10 :=
  ⟨VertexEPrice.grid,VertexEPrice.loss,VertexECredit.B,VertexECredit.C,
   by decide,VertexEPrice.checked,VertexECredit.checked⟩

def tableF : Table 10 :=
  ⟨VertexFPrice.grid,VertexFPrice.loss,VertexFCredit.B,VertexFCredit.C,
   by decide,VertexFPrice.checked,VertexFCredit.checked⟩

def tableG : Table 10 :=
  ⟨VertexGPrice.grid,VertexGPrice.loss,VertexGCredit.B,VertexGCredit.C,
   by decide,VertexGPrice.checked,VertexGCredit.checked⟩

end Scan

end
end HP3D.Profile.Compact
