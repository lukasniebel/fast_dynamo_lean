/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Dynamics.Flow.VariationalEquation
public import FastDynamo.Analysis.LiouvilleFormula

/-!
# `det DΦ_t = 1` by Liouville's formula

The proof of `cor:ideal-growth` says "Liouville's formula and `Div u = 0` give `det DΦ_t = 1` almost
everywhere".  This module carries that out, at every point:

* `trace_literalFDeriv_literalVelocity` — `tr ∇u = div u = 0`;
* `hasDerivAt_det_flowFDeriv` — Liouville's formula along a trajectory,
  `d/dt det DΦ_t(x) = tr(∇u(Φ_t x)) det DΦ_t(x)`, from the variational equation
  `hasDerivAt_flowFDeriv` (`FastDynamo/Dynamics/Flow/VariationalEquation.lean`) and
  `hasDerivAt_det_of_hasDerivAt_comp` (`FastDynamo/Analysis/LiouvilleFormula.lean`);
* `det_flowFDeriv_eq_one_of_nonneg` — hence `det DΦ_t(x) = 1`, for `0 ≤ tau`;
* `fullFlowData` — the periodised plane flow `fullFlow` with its unit Jacobian, the datum at which
  the measure preservation of `Φ_t` and the Cauchy transport are defined.

A definition of the development carries no hypothesis on the parameters
(`FastDynamo/Conventions.lean`), so `fullFlowData` needs the unit Jacobian for every real `tau`.  The
transverse block of `DΦ_t` does not depend on `tau`, and `det DΦ_t` is the determinant of that block,
so the case `tau = 0` gives it (`det_fderiv_planePeriodizedTransverseFlow`).
-/

@[expose] public section

namespace FastDynamo

noncomputable section

namespace ScaleFamily.TorusCellPlacement

open FullVelocityConcrete

variable {p : LocalSeedParameters} {r : ScaleRatios p}
variable (h : PonomarenkoSmoothingWidth)
variable (P : TorusCellPlacement (r := r) (1 + (h : ℝ)))
variable (angularSpeed axialSpeed tau : ℝ)

/-- **`tr ∇u = 0`** at every point of the torus: the velocity is divergence free. -/
theorem trace_literalFDeriv_literalVelocity (htau : 0 ≤ tau) (x : Torus 3) :
    LinearMap.trace ℝ R3 (literalFDeriv (literalVelocity
      (parameterizedFullGlobalRealTorusSource h P angularSpeed axialSpeed tau)) x :
        R3 →ₗ[ℝ] R3) = 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    ← sum_literalFDeriv_literalVelocity_diag h P angularSpeed axialSpeed tau htau x, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [LinearMap.toMatrix_apply]

/-- **Liouville's formula for the particle flow**:
`d/dt det DΦ_t(x) = tr(∇u(Φ_t x)) det DΦ_t(x)`, at every point and every time. -/
theorem hasDerivAt_det_flowFDeriv (htau : 0 ≤ tau) (t : ℝ) (x : Torus 3) :
    HasDerivAt (fun s : ℝ ↦ (flowFDeriv h P angularSpeed axialSpeed tau s x).det)
      (LinearMap.trace ℝ R3 (literalFDeriv (literalVelocity
          (parameterizedFullGlobalRealTorusSource h P angularSpeed axialSpeed tau))
          (literalFlow h P angularSpeed axialSpeed tau t x) : R3 →ₗ[ℝ] R3) *
        (flowFDeriv h P angularSpeed axialSpeed tau t x).det) t :=
  hasDerivAt_det_of_hasDerivAt_comp (hasDerivAt_flowFDeriv h P angularSpeed axialSpeed tau htau t x)

/-- **`det DΦ_t(x) = 1`** (proof of `cor:ideal-growth`): the determinant is `1` at `t = 0`, and by
Liouville's formula and `div u = 0` it is constant in the time. -/
theorem det_flowFDeriv_eq_one_of_nonneg (htau : 0 ≤ tau) (t : ℝ) (x : Torus 3) :
    (flowFDeriv h P angularSpeed axialSpeed tau t x).det = 1 :=
  det_eq_one_of_hasDerivAt_comp
    (fun s ↦ hasDerivAt_flowFDeriv h P angularSpeed axialSpeed tau htau s x)
    (congrFun (fullFlow h P angularSpeed axialSpeed tau).flowFDeriv_zero x)
    (fun _ ↦ trace_literalFDeriv_literalVelocity h P angularSpeed axialSpeed tau htau _) t

/-- **The transverse Jacobian is `1`**, at every point of the plane: `det DΦ_t` is the determinant
of its transverse block, which depends neither on the axial speed nor on `tau`. -/
theorem det_fderiv_planePeriodizedTransverseFlow (t : ℝ) (y : ℝ × ℝ) :
    LinearMap.det ((fderiv ℝ (planePeriodizedTransverseFlow h P angularSpeed t) y :
      (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ)) = 1 := by
  have hdet := det_flowFDeriv_eq_one_of_nonneg h P angularSpeed 0 0 le_rfl t
    (literalTorusPoint (!₂[y.1, y.2, 0] : R3))
  rw [flowFDeriv, PeriodizedPlaneFlow.flowFDeriv_literalTorusPoint,
    PeriodizedPlaneFlow.flowFDerivPlane, det_flowBlockCLM] at hdet
  exact hdet

/-- **The datum of the paper's particle flow**: the periodised plane flow `fullFlow` together with
its unit Jacobian.  Measure preservation, `idealSymbol` and `idealTransport` are the generic
constructions of `FastDynamo/Dynamics/Flow/PeriodizedFlowData.lean` and
`FastDynamo/Dynamics/Flow/PeriodizedFlowSymbol.lean` at this datum. -/
@[reducible] def fullFlowData : PeriodizedPlaneFlowData where
  toPeriodizedPlaneFlow := fullFlow h P angularSpeed axialSpeed tau
  det_fderiv_flow := det_fderiv_planePeriodizedTransverseFlow h P angularSpeed
  flow_mem_pairUnitIocBox := fun t _ hx ↦
    planePeriodizedTransverseFlow_mem_pairUnitIocBox h P angularSpeed t hx

/-- **`det DΦ_t = 1`** at every point and every time, for every value of the parameters. -/
theorem det_flowFDeriv (t : ℝ) (x : Torus 3) :
    (flowFDeriv h P angularSpeed axialSpeed tau t x).det = 1 :=
  (fullFlowData h P angularSpeed axialSpeed tau).det_flowFDeriv t x

end ScaleFamily.TorusCellPlacement

end

end FastDynamo
