/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Global.TorusVelocityConcrete
public import FastDynamo.Global.TorusAxialVelocityConcrete

/-!
# The representatives of the transverse global velocity

The pointwise representatives of the global velocity `eq:global-u` and of its first derivatives on
the transverse torus: the disjoint-support sums of the rescaled helical cells
(`parameterizedHelicalGlobalRealTorusSource`, `parameterizedHelicalGlobalRealTorusFirstDerivative`)
and their complex-valued sums with the added axial velocities
(`parameterizedFullGlobalTorusSource`, `parameterizedFullGlobalTorusFirstDerivative`).  The field
is real and transversally divergence free at every point, and equals the local copy plus the
constant axial shift on every local core.

The element of `W^{1,∞}` with these representatives is constructed in
`Global/TorusGlobalVelocityGraph.lean`, once the field is known to be Lipschitz.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open Filter MeasureTheory Set WithLp
open scoped BigOperators ENNReal Topology

namespace ScaleFamily.TorusCellPlacement

variable {p : LocalSeedParameters} {r : ScaleRatios p}

namespace FullVelocityConcrete

open EuclideanCellSourceCertificate

/-! ## The raw real helical global field -/

section Helical

variable (h : PonomarenkoSmoothingWidth)
variable (P : TorusCellPlacement (r := r) (1 + (h : ℝ)))
variable (angularSpeed axialSpeed : ℝ)

/-- Real representative of the pointwise disjoint helical value series. -/
def parameterizedHelicalGlobalRealTorusSource
    (q : TransverseTorus) : R3 :=
  vecRe (parameterizedHelicalGlobalTorusSource
    h P angularSpeed axialSpeed q)

/-- Real representative of one pointwise disjoint helical derivative
series. -/
def parameterizedHelicalGlobalRealTorusFirstDerivative
    (j : Fin 2) (q : TransverseTorus) : R3 :=
  vecRe (parameterizedHelicalGlobalTorusFirstDerivative
    h P angularSpeed axialSpeed j q)

/-- Complexifying the real part of the global helical value returns the original field, the
helical series being pointwise real. -/
theorem complexify_parameterizedHelicalGlobalRealTorusSource
    (q : TransverseTorus) :
    complexifyR3
        (parameterizedHelicalGlobalRealTorusSource
          h P angularSpeed axialSpeed q) =
      parameterizedHelicalGlobalTorusSource
        h P angularSpeed axialSpeed q := by
  apply PiLp.ext
  intro i
  apply Complex.ext
  · simp [parameterizedHelicalGlobalRealTorusSource, vecRe,
      complexifyR3_apply]
  · simp [parameterizedHelicalGlobalRealTorusSource, vecRe,
      complexifyR3_apply,
      parameterizedHelicalGlobalTorusSource_pointwiseReal]

/-- Complexifying the real part of a global helical displayed derivative returns the original
field, the derivative series being pointwise real. -/
theorem complexify_parameterizedHelicalGlobalRealTorusFirstDerivative
    (j : Fin 2) (q : TransverseTorus) :
    complexifyR3
        (parameterizedHelicalGlobalRealTorusFirstDerivative
          h P angularSpeed axialSpeed j q) =
      parameterizedHelicalGlobalTorusFirstDerivative
        h P angularSpeed axialSpeed j q := by
  apply PiLp.ext
  intro i
  apply Complex.ext
  · simp [parameterizedHelicalGlobalRealTorusFirstDerivative, vecRe,
      complexifyR3_apply]
  · simp [parameterizedHelicalGlobalRealTorusFirstDerivative, vecRe,
      complexifyR3_apply,
      parameterizedHelicalGlobalTorusFirstDerivative_pointwiseReal]

end Helical

/-! ## The single full global velocity -/

section Full

variable (h : PonomarenkoSmoothingWidth)
variable (P : TorusCellPlacement (r := r) (1 + (h : ℝ)))
variable (angularSpeed axialSpeed tau : ℝ)

/-- Literal complex representative of the full global value. -/
def parameterizedFullGlobalTorusSource (q : TransverseTorus) : C3 :=
  parameterizedHelicalGlobalTorusSource h P angularSpeed axialSpeed q +
    complexifyR3 (P.axialOffsetGlobalTorus tau q)

/-- Literal complex representative of one full global derivative. -/
def parameterizedFullGlobalTorusFirstDerivative
    (j : Fin 2) (q : TransverseTorus) : C3 :=
  parameterizedHelicalGlobalTorusFirstDerivative
      h P angularSpeed axialSpeed j q +
    complexifyR3 (P.axialOffsetGlobalTorusDerivative tau j q)

/-- The full global velocity is pointwise real: every component of its complex representative has
vanishing imaginary part. -/
theorem parameterizedFullGlobalTorusSource_pointwiseReal
    (q : TransverseTorus) (i : Fin 3) :
    (parameterizedFullGlobalTorusSource
      h P angularSpeed axialSpeed tau q i).im = 0 := by
  simp [parameterizedFullGlobalTorusSource, complexifyR3_apply,
    parameterizedHelicalGlobalTorusSource_pointwiseReal]

/-- The full global velocity is pointwise transversally divergence free,
`∂_1 u_1 + ∂_2 u_2 = 0`: both the helical cells and the added axial fields have this property
separately. -/
theorem parameterizedFullGlobalTorusFirstDerivative_transverseDivergence
    (q : TransverseTorus) :
    parameterizedFullGlobalTorusFirstDerivative
          h P angularSpeed axialSpeed tau 0 q 0 +
      parameterizedFullGlobalTorusFirstDerivative
          h P angularSpeed axialSpeed tau 1 q 1 = 0 := by
  change
    (parameterizedHelicalGlobalTorusFirstDerivative
        h P angularSpeed axialSpeed 0 q 0 +
      ((P.axialOffsetGlobalTorusDerivative tau 0 q 0 : ℝ) : ℂ)) +
    (parameterizedHelicalGlobalTorusFirstDerivative
        h P angularSpeed axialSpeed 1 q 1 +
      ((P.axialOffsetGlobalTorusDerivative tau 1 q 1 : ℝ) : ℂ)) = 0
  rw [add_add_add_comm,
    parameterizedHelicalGlobalTorusFirstDerivative_transverseDivergence]
  simp only [zero_add]
  rw [← Complex.ofReal_add,
    P.axialOffsetGlobalTorusDerivative_transverseDivergence tau q]
  rfl

/-- On the local-flow core, the full global field is exactly the helical
cell value plus the paper's constant axial shift. -/
theorem parameterizedFullGlobalTorusSource_eq_cell_add_axialShift_of_mem_core
    (n : ℕ) {x : ℝ × ℝ}
    (hx : x ∈ P.scaleFamily.localCoreDisk (1 + (h : ℝ)) n) :
    parameterizedFullGlobalTorusSource h P angularSpeed axialSpeed tau
        (transverseTorusPoint x) =
      (parameterizedHelicalEuclideanCellCertificate
          h P angularSpeed axialSpeed n).torusSource
            (transverseTorusPoint x) +
        complexifyR3
          (P.scaleFamily.axialAmplitude tau n • axialUnitR3) := by
  have hbuffer : x ∈ P.scaleFamily.bufferDisk n :=
    P.scaleFamily.localCoreDisk_subset_bufferDisk P.supportFit n hx
  have hq : transverseTorusPoint x ∈ P.torusBufferDisk n :=
    ⟨x, hbuffer, rfl⟩
  have hplateau : pairEuclideanDist x (P.scaleFamily.cellCenter n) ≤
      3 * P.scaleFamily.bufferRadius n / 4 := by
    have hcore : dist x (P.scaleFamily.cellCenter n) <
        (1 + (h : ℝ)) * P.scaleFamily.ell n := hx
    have hfit := P.supportFit n
    have hcmp :=
      pairEuclideanDist_le_two_mul_dist x (P.scaleFamily.cellCenter n)
    linarith [P.scaleFamily.bufferRadius_pos n]
  rw [parameterizedFullGlobalTorusSource,
    parameterizedHelicalGlobalTorusSource_eq_cell_of_mem_buffer
      h P angularSpeed axialSpeed hq,
    P.axialOffsetGlobalTorus_eq_cell_of_mem_buffer tau hq,
    P.axialOffsetTorus_eq_axialAmplitude_of_core tau n hplateau]

end Full

end FullVelocityConcrete

end ScaleFamily.TorusCellPlacement

end

end FastDynamo
