module

public import AllRadii
public import P256.Assembly
public import P256.ClaimI.Final
public import P256.ClaimII.Final

@[expose] public section

namespace P256

/-- The short-arc bound implies the nodal width estimate. -/
theorem cg_implies_conjecture1 : CGBound → Conjecture1 := by
  exact fun hCG ↦ Assembly.assembly hCG ClaimI.claimI ClaimII.claimII

/-- The nodal width estimate for regular arcs of nonzero real toral eigenfunctions. -/
theorem conjecture1 : Conjecture1 :=
  cg_implies_conjecture1 ShortArc.conjecture_12_1

end P256
