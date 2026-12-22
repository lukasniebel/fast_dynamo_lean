/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Dynamics.Flow.Liouville

/-!
# The particle flow preserves the volume of the three-torus

This module is the measure-preservation clause of `IsIdealInductionGroup`
(`FastDynamo/Dynamics/ParticleFlow.lean`), the paper's

> Liouville's formula and `Div u = 0` give `det DΦ_t = 1` almost everywhere.  Since `Φ_t` is
> bi-Lipschitz, the area formula shows that it preserves Lebesgue measure.

(proof of `cor:ideal-growth`).  The first sentence is `FastDynamo/Dynamics/Flow/Liouville.lean`, the
second `FastDynamo/Dynamics/Flow/AreaFormula.lean`, applied to the periodic lift of `Φ_t` in
`FastDynamo/Dynamics/Flow/PeriodizedFlowData.lean`.  Measure preservation makes the upper bound
`‖𝒯₀(t) B_in‖₂ ≤ C_L (1 + |t|) ‖B_in‖₂` of `cor:ideal-growth` an estimate about `‖DΦ_t‖_∞` alone.

The corollary `quasiMeasurePreserving_literalFlow` pulls almost-everywhere statements back along
`Φ_t`, the device of `eq:ideal-cauchy-formula`.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open MeasureTheory

namespace ScaleFamily.TorusCellPlacement

variable {p : LocalSeedParameters} {r : ScaleRatios p}
variable (h : PonomarenkoSmoothingWidth)
variable (P : TorusCellPlacement (r := r) (1 + (h : ℝ)))
variable (angularSpeed axialSpeed tau : ℝ)

/-- **The particle flow preserves the volume of the literal three-torus**: by the area formula, from
`det DΦ_t = 1` (proof of `cor:ideal-growth`).  This is the `measurePreserving` field of
`IsIdealInductionGroup`. -/
theorem measurePreserving_literalFlow (t : ℝ) :
    MeasurePreserving (literalFlow h P angularSpeed axialSpeed tau t)
      (volume : Measure (Torus 3)) volume :=
  (fullFlowData h P angularSpeed axialSpeed tau).measurePreserving_literalFlow t

/-- The particle flow is quasi measure preserving.  This is the form in which almost-everywhere
statements are pulled back along `Φ_t` in the Cauchy formula `eq:ideal-cauchy-formula`. -/
theorem quasiMeasurePreserving_literalFlow (t : ℝ) :
    QuasiMeasurePreserving (literalFlow h P angularSpeed axialSpeed tau t)
      (volume : Measure (Torus 3)) volume :=
  (fullFlowData h P angularSpeed axialSpeed tau).quasiMeasurePreserving_literalFlow t

end ScaleFamily.TorusCellPlacement

end

end FastDynamo
