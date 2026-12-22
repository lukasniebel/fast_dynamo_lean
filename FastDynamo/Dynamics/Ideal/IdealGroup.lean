/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Dynamics.Ideal.WeakSolutionUniqueness
public import FastDynamo.Dynamics.Ideal.SolenoidalInvariance
public import FastDynamo.Dynamics.Ideal.StrongContinuity
public import FastDynamo.Dynamics.Flow.ParticleFlowProof

/-!
# The ideal induction group of the constructed velocity

This module assembles the last conjunct of `MainLagrangianClauses`
(`FastDynamo/Dynamics/ParticleFlow.lean`) for the velocity
`literalVelocity (parameterizedFullGlobalRealTorusSource h P angularSpeed axialSpeed tau)`:
the ideal induction equation of `cor:ideal-growth` has a solution group on `L²_σ(T³; ℂ³)`,
it is the only one, and it obeys the two-sided per-datum bounds
`‖B‖/(C_L(1+|t|)) ≤ ‖𝒯₀(t)B‖ ≤ C_L(1+|t|)‖B‖` and the per-datum zero growth rate.  The paper
states the bounds and the rate inside `cor:ideal-growth`.  The group is constructed by the
Cauchy formula as in the proof of `cor:ideal-growth`; that it solves the equation in the weak
sense of `FastDynamo/Dynamics/IdealWeakForm.lean` is `isIdealSolutionGroup_idealGroup`
(`.../Ideal/WeakSolution.lean`), and that every solution group equals it is
`IsIdealSolutionGroup.eq_idealGroup` (`.../Ideal/WeakSolutionUniqueness.lean`).

Everything analytic is proved in the modules imported here; this module is bookkeeping of three
kinds.

1. **The structure `IsIdealInductionGroup`.**  Its nine fields are discharged one by one by
   `FastDynamo/Dynamics/Flow/ParticleFlowProof.lean` (the ODE), `.../Flow/FlowDerivative.lean`
   (the everywhere-defined differential of the lift, which gives the `∀ᵐ` field from a `∀`),
   `.../Flow/MeasurePreserving.lean` (measure preservation),
   `.../Ideal/SolenoidalInvariance.lean` (the corestricted group `idealGroup` and its group law),
   `.../Ideal/StrongContinuity.lean` (continuity in `t`, transported to the subspace by
   `continuous_induced_rng`), `.../Ideal/CauchyOperator.lean` (the Cauchy formula
   `eq:ideal-cauchy-formula`), `.../Ideal/WeakSolution.lean` (the weak solution property) and
   `.../Ideal/WeakSolutionUniqueness.lean` (uniqueness of the solution group).

2. **One constant for two clauses.**  `MainLagrangianClauses` quantifies a *single* `C_L ≥ 1`
   that serves both the Lipschitz clause `eq:linear-flow-lipschitz` and the per-datum bounds of
   `cor:ideal-growth`, as in the paper.  It is `flowCL … = 4(1 + slope)` of
   `FastDynamo/Dynamics/Flow/PlaneFlowLipschitz.lean`: the operator bound
   `flowDerivativeBound … t = 4(1 + |t| · slope)` of `.../Ideal/CauchyOperator.lean` is at most
   `flowCL … (1 + |t|)`.

3. **The rate.**  `t⁻¹ log(‖𝒯₀(t)B‖ / ‖B‖) → 0` is the squeeze between `± t⁻¹ log(C_L(1 + t))`
   of the last step of the proof of `cor:ideal-growth`, `tendsto_inv_mul_log_of_two_sided` of
   `FastDynamo/Analysis/LogLinearGrowth.lean`, applied to the two-sided bounds.

The delivered bundle is `existsIdealGroupClauses`, whose statement is character-for-character the
last conjunct of `MainLagrangianClauses` at `CL := flowCL …`; the assembly module has
only to supply the four earlier clauses and pick the same constant.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open MeasureTheory

namespace ScaleFamily.TorusCellPlacement

open FullVelocityConcrete

variable {p : LocalSeedParameters} {r : ScaleRatios p}
variable (h : PonomarenkoSmoothingWidth)
variable (P : TorusCellPlacement (r := r) (1 + (h : ℝ)))
variable (angularSpeed axialSpeed tau : ℝ)

/-! ## The operator bound at the constant of the flow -/

/-- **`‖𝒯₀(t)‖ ≤ C_L (1 + |t|)` with the constant of `eq:linear-flow-lipschitz`**: the bound
`flowDerivativeBound … t = 4(1 + |t| s)` of the differential of the flow is at most
`C_L (1 + |t|)`, `C_L = flowCL … = 4(1 + s)` (the last step of the proof of
`cor:ideal-growth`). -/
theorem flowDerivativeBound_le_flowCL_mul (htau : 0 ≤ tau) (t : ℝ) :
    flowDerivativeBound h P angularSpeed axialSpeed tau t ≤
      flowCL h P angularSpeed axialSpeed tau * (1 + |t|) := by
  have hslope := flowLipschitzSlope_nonneg h P angularSpeed axialSpeed tau htau
  rw [flowDerivativeBound_eq, flowCL]
  nlinarith [abs_nonneg t]

/-! ## The ideal induction group -/

/-- **The ideal induction group of the constructed velocity** (`cor:ideal-growth`):
the corestriction `idealGroup` of the Cauchy transport to `L²_σ(T³; ℂ³)` is the solution group
of the ideal induction equation of `literalVelocity (parameterizedFullGlobalRealTorusSource …)`,
with particle flow `literalFlow …` and differential `flowFDeriv …`.

The nine fields, in order:

* `particleFlow` — `isParticleFlow_literalFlow` (`.../Flow/ParticleFlowProof.lean`,
  `prop:particle-flow`, `eq:explicit-particle-flow`);
* `hasFDerivAt` — `hasFDerivAt_literalFlowLift` (`.../Flow/FlowDerivative.lean`) holds at
  **every** point of the cover, so the almost-everywhere clause (Rademacher, in the proof of
  `cor:ideal-growth`) is
  `Filter.Eventually.of_forall` of it, with the lift `literalFlowLift … t` supplied by
  `isLiteralTorusLift_literalFlow` (`.../Flow/TorusFlow.lean`);
* `measurePreserving` — `measurePreserving_literalFlow` (`.../Flow/MeasurePreserving.lean`,
  `det DΦ_t = 1`);
* `group_zero`, `group_add` — `idealGroup_zero`, `idealGroup_add`
  (`.../Ideal/SolenoidalInvariance.lean`);
* `strongly_continuous` — `strongly_continuous_idealTransport`
  (`.../Ideal/StrongContinuity.lean`) read through `idealGroup_coe` and lifted to
  the subspace by `continuous_induced_rng`, the topology of a submodule being the induced one;
* `cauchy` — `idealTransport_cauchy` (`.../Ideal/CauchyOperator.lean`) applied to the coerced
  datum, which *is* the field because `idealGroup_coe` is definitional
  (`eq:ideal-cauchy-formula`);
* `solutionGroup` — `isIdealSolutionGroup_idealGroup` (`.../Ideal/WeakSolution.lean`): every
  orbit is a weak solution, by the Cauchy formula differentiated along the flow;
* `unique` — `IsIdealSolutionGroup.eq_idealGroup` (`.../Ideal/WeakSolutionUniqueness.lean`):
  every solution group is `idealGroup`, by pulling the weak identity back along the flow and
  Grönwall's inequality.

The group laws, strong continuity, the Cauchy formula, the weak form and uniqueness are the
facts the paper establishes in the proof of `cor:ideal-growth`. -/
theorem isIdealInductionGroup_idealGroup (htau : 0 ≤ tau) :
    IsIdealInductionGroup
      (literalVelocity (parameterizedFullGlobalRealTorusSource h P angularSpeed axialSpeed tau))
      (literalFlow h P angularSpeed axialSpeed tau)
      (flowFDeriv h P angularSpeed axialSpeed tau)
      (fun t : ℝ ↦ idealGroup h P angularSpeed axialSpeed tau t) where
  particleFlow := isParticleFlow_literalFlow h P angularSpeed axialSpeed tau
  hasFDerivAt := fun t ↦
    ⟨literalFlowLift h P angularSpeed axialSpeed tau t,
      isLiteralTorusLift_literalFlow h P angularSpeed axialSpeed tau t,
      Filter.Eventually.of_forall (hasFDerivAt_literalFlowLift h P angularSpeed axialSpeed tau t)⟩
  measurePreserving := fun t ↦ measurePreserving_literalFlow h P angularSpeed axialSpeed tau t
  group_zero := idealGroup_zero h P angularSpeed axialSpeed tau htau
  group_add := idealGroup_add h P angularSpeed axialSpeed tau htau
  strongly_continuous := by
    intro B
    refine continuous_induced_rng.2 ?_
    have hmain := strongly_continuous_idealTransport h P angularSpeed axialSpeed tau htau
      (B : LiteralC3L2)
    exact hmain.congr fun t ↦ (idealGroup_coe h P angularSpeed axialSpeed tau htau t B).symm
  cauchy := fun t B ↦ by
    rw [idealGroup_coe h P angularSpeed axialSpeed tau htau t B]
    exact idealTransport_cauchy h P angularSpeed axialSpeed tau htau t (B : LiteralC3L2)
  solutionGroup := isIdealSolutionGroup_idealGroup h P angularSpeed axialSpeed tau htau
  unique := fun _ hT' ↦ IsIdealSolutionGroup.eq_idealGroup h P angularSpeed axialSpeed tau htau hT'

/-- **The two-sided per-datum bounds of `cor:ideal-growth`** (proved in the last step of its
proof), in the shape `MainLagrangianClauses` states them, at `C_L := flowCL …`:

```
  ‖B‖ / (C_L(1 + |t|)) ≤ ‖𝒯₀(t)B‖ ≤ C_L(1 + |t|) ‖B‖ .
```

The upper bound is `norm_idealGroup_apply_le`; the lower bound is
`norm_le_mul_norm_idealGroup` (both `.../Ideal/SolenoidalInvariance.lean`), the upper bound
applied to `B = 𝒯₀(-t)𝒯₀(t)B`, read at `t` instead of `-t` through `flowDerivativeBound_neg` (the
bound is even in the time). -/
theorem norm_idealGroup_bounds (htau : 0 ≤ tau) (t : ℝ) (B : literalSolenoidalSubspace) :
    ‖B‖ / (flowCL h P angularSpeed axialSpeed tau * (1 + |t|)) ≤
        ‖idealGroup h P angularSpeed axialSpeed tau t B‖ ∧
      ‖idealGroup h P angularSpeed axialSpeed tau t B‖ ≤
        flowCL h P angularSpeed axialSpeed tau * (1 + |t|) * ‖B‖ := by
  have hCL := flowDerivativeBound_le_flowCL_mul h P angularSpeed axialSpeed tau htau t
  have hden : (0 : ℝ) < flowCL h P angularSpeed axialSpeed tau * (1 + |t|) := by
    have hpos := flowCL_pos h P angularSpeed axialSpeed tau htau
    have habs : (0 : ℝ) < 1 + |t| := by positivity
    positivity
  refine ⟨?_, ?_⟩
  · have hlow := norm_le_mul_norm_idealGroup h P angularSpeed axialSpeed tau htau t B
    rw [flowDerivativeBound_neg] at hlow
    rw [div_le_iff₀ hden]
    nlinarith [norm_nonneg (idealGroup h P angularSpeed axialSpeed tau t B)]
  · have hup := norm_idealGroup_apply_le h P angularSpeed axialSpeed tau htau t B
    nlinarith [norm_nonneg B]

/-- **Every non-zero ideal solution has exponential growth rate zero** (the last sentence of
`cor:ideal-growth`): the two-sided bounds trap `‖𝒯₀(t)B‖ / ‖B‖` between `1/(C_L(1 + t))` and
`C_L(1 + t)` for `t > 0`, and `tendsto_inv_mul_log_of_two_sided` squeezes the rate to `0`. -/
theorem tendsto_inv_mul_log_norm_idealGroup (htau : 0 ≤ tau) (B : literalSolenoidalSubspace)
    (hB : B ≠ 0) :
    Filter.Tendsto
      (fun t : ℝ ↦ t⁻¹ * Real.log (‖idealGroup h P angularSpeed axialSpeed tau t B‖ / ‖B‖))
      Filter.atTop (nhds (0 : ℝ)) := by
  have hCL := flowCL_pos h P angularSpeed axialSpeed tau htau
  have hnB : (0 : ℝ) < ‖B‖ := norm_pos_iff.2 hB
  refine tendsto_inv_mul_log_of_two_sided hCL (fun t ht ↦ ?_) fun t ht ↦ ?_
  · have hden : (0 : ℝ) < flowCL h P angularSpeed axialSpeed tau * (1 + t) := by
      positivity
    have hlow := (norm_idealGroup_bounds h P angularSpeed axialSpeed tau htau t B).1
    rw [abs_of_nonneg ht.le, div_le_iff₀ hden] at hlow
    rw [div_le_div_iff₀ hden hnB, one_mul]
    linarith
  · have hup := (norm_idealGroup_bounds h P angularSpeed axialSpeed tau htau t B).2
    rw [abs_of_nonneg ht.le] at hup
    rw [div_le_iff₀ hnB]
    exact hup

/-- **The last conjunct of `MainLagrangianClauses`, delivered** (`cor:ideal-growth`, whose
group is the `𝒯₀` fixed in §1.2 before `thm:main`): at the witnesses
`DΦ := flowFDeriv …` and
`T := idealGroup … htau`, the ideal induction group exists (as the unique solution group),
obeys the two-sided bounds with
`C_L := flowCL …` and has vanishing per-datum growth rate.

This is the statement the assembly module plugs into `MainLagrangianClauses` after supplying the
flow clauses (`isParticleFlow_literalFlow`, `forall_literalFlow_neg_literalFlow` and
`exists_lipschitzWith_literalFlow`, at the same constant) and the entropy clause. -/
theorem existsIdealGroupClauses (htau : 0 ≤ tau) :
    ∃ (DΦ : ℝ → Torus 3 → (R3 →L[ℝ] R3))
      (T : ℝ → literalSolenoidalSubspace →L[ℂ] literalSolenoidalSubspace),
      IsIdealInductionGroup
        (literalVelocity (parameterizedFullGlobalRealTorusSource h P angularSpeed axialSpeed tau))
        (literalFlow h P angularSpeed axialSpeed tau) DΦ T ∧
      (∀ (t : ℝ) (B : literalSolenoidalSubspace),
        ‖B‖ / (flowCL h P angularSpeed axialSpeed tau * (1 + |t|)) ≤ ‖T t B‖ ∧
          ‖T t B‖ ≤ flowCL h P angularSpeed axialSpeed tau * (1 + |t|) * ‖B‖) ∧
      (∀ B : literalSolenoidalSubspace, B ≠ 0 →
        Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log (‖T t B‖ / ‖B‖))
          Filter.atTop (nhds (0 : ℝ))) :=
  ⟨flowFDeriv h P angularSpeed axialSpeed tau,
    fun t : ℝ ↦ idealGroup h P angularSpeed axialSpeed tau t,
    isIdealInductionGroup_idealGroup h P angularSpeed axialSpeed tau htau,
    norm_idealGroup_bounds h P angularSpeed axialSpeed tau htau,
    tendsto_inv_mul_log_norm_idealGroup h P angularSpeed axialSpeed tau htau⟩

end ScaleFamily.TorusCellPlacement

end

end FastDynamo
