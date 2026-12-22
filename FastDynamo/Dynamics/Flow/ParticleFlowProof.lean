/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Dynamics.Flow.Trajectory

/-!
# The particle flow of the constructed velocity

The flow equation of §4 of the paper reads

```
  d/dt Φ_t(x) = u(Φ_t(x)),        Φ_0(x) = x,
```

and `IsParticleFlow v Φ` (`FastDynamo/Dynamics/ParticleFlow.lean`) states it with the derivative
read along a lift of the trajectory to the universal cover `ℝ³`.  The constructed velocity is
Lipschitz (`lem:global-velocity`), so it has a particle flow by the Cauchy–Lipschitz theorem
(`exists_isParticleFlow_of_lipschitzWith`, `Flow/CauchyLipschitz.lean`).  Following its
trajectories, as in the proof of `prop:particle-flow` (`Flow/Trajectory.lean`), shows that this flow
is the explicit map `literalFlow` of `eq:explicit-particle-flow`.

## Contents

* `literalFlow_unique` — every particle flow of the velocity is `literalFlow`.
* `isParticleFlow_literalFlow` — `IsParticleFlow (literalVelocity …) (literalFlow …)`: the
  Cauchy–Lipschitz flow is a particle flow, and it is `literalFlow`.
* `hasDerivAt_literalFlowLift` — the flow equation along the lift `literalFlowLift … t a`, for every
  `a ∈ ℝ³`.
* `forall_literalFlow_neg_literalFlow`, `exists_lipschitzWith_literalFlow` — the inverse clause
  `Φ_t^{-1} = Φ_{-t}` and the Lipschitz clause `eq:linear-flow-lipschitz` of
  `MainLagrangianClauses`, the latter with the constant `flowCL` of
  `FastDynamo/Dynamics/Flow/PlaneFlowLipschitz.lean`.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open Filter Metric Set
open scoped NNReal Topology

namespace ScaleFamily.TorusCellPlacement

open FullVelocityConcrete

variable {p : LocalSeedParameters} {r : ScaleRatios p}
variable (h : PonomarenkoSmoothingWidth)
variable (P : TorusCellPlacement (r := r) (1 + (h : ℝ)))
variable (angularSpeed axialSpeed tau : ℝ)

/-! ## The particle flow is the explicit map -/

/-- **`eq:explicit-particle-flow` for the particle flow** (`prop:particle-flow`): every map `Φ`
satisfying the flow equation of the constructed velocity is `literalFlow`.  The lift of each
trajectory solves the equation on `ℝ³`, and `eq_literalFlowLift_of_hasDerivAt` identifies it. -/
theorem literalFlow_unique {Φ : ℝ → Torus 3 → Torus 3}
    (hΦ : IsParticleFlow
      (literalVelocity (parameterizedFullGlobalRealTorusSource h P angularSpeed axialSpeed tau))
      Φ) :
    Φ = literalFlow h P angularSpeed axialSpeed tau := by
  funext t x
  obtain ⟨γ, hγΦ, hγ⟩ := hΦ.ode x
  have hsol := eq_literalFlowLift_of_hasDerivAt h P angularSpeed axialSpeed tau (γ := γ)
    (fun s ↦ hγΦ s ▸ hγ s) t
  rw [hγΦ t, hsol, literalTorusPoint_literalFlowLift, ← hγΦ 0, hΦ.initial]

/-- **`Φ` is the particle flow of the velocity** (the flow equation at the start of §4, for the
map of `eq:explicit-particle-flow`): `Φ_0 = id` and `d/dt Φ_t(x) = u(Φ_t(x))`, the derivative read
along a periodic lift of the trajectory.  The Cauchy–Lipschitz theorem gives a particle flow of the
Lipschitz velocity, and `literalFlow_unique` identifies it with `literalFlow`. -/
theorem isParticleFlow_literalFlow :
    IsParticleFlow
      (literalVelocity (parameterizedFullGlobalRealTorusSource h P angularSpeed axialSpeed tau))
      (literalFlow h P angularSpeed axialSpeed tau) := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_literalVelocity h P angularSpeed axialSpeed tau
  obtain ⟨Φ, hΦ⟩ := exists_isParticleFlow_of_lipschitzWith hK
  rwa [literalFlow_unique h P angularSpeed axialSpeed tau hΦ] at hΦ

/-- **The flow equation along the lift**: `t ↦ literalFlowLift … t a` is the solution through `a` of
the flow equation on the universal cover. -/
theorem hasDerivAt_literalFlowLift (t : ℝ) (a : R3) :
    HasDerivAt (fun s : ℝ ↦ literalFlowLift h P angularSpeed axialSpeed tau s a)
      (literalVelocity (parameterizedFullGlobalRealTorusSource h P angularSpeed axialSpeed tau)
        (literalTorusPoint (literalFlowLift h P angularSpeed axialSpeed tau t a))) t := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_literalVelocity h P angularSpeed axialSpeed tau
  obtain ⟨γ, rfl, hγ⟩ := exists_forall_hasDerivAt_lift_of_lipschitzWith hK a
  have hsol : γ = fun s : ℝ ↦ literalFlowLift h P angularSpeed axialSpeed tau s (γ 0) :=
    funext fun s ↦ eq_literalFlowLift_of_hasDerivAt h P angularSpeed axialSpeed tau hγ s
  have hγt := hγ t
  rw [hsol] at hγt
  exact hγt

/-! ## The clauses of `MainLagrangianClauses` carried by the flow -/

/-- **`Φ_t⁻¹ = Φ_{−t}`** (proof of `prop:particle-flow`), in the shape the clause of
`MainLagrangianClauses` asks for.  This is `literalFlow_neg_literalFlow`
(`Flow/TorusFlow.lean`), re-exported. -/
theorem forall_literalFlow_neg_literalFlow :
    ∀ (t : ℝ) (x : Torus 3),
      literalFlow h P angularSpeed axialSpeed tau (-t)
        (literalFlow h P angularSpeed axialSpeed tau t x) = x :=
  literalFlow_neg_literalFlow h P angularSpeed axialSpeed tau

/-- **The Lipschitz clause** `eq:linear-flow-lipschitz` (statement of `prop:particle-flow`), in
the shape the clause of `MainLagrangianClauses` asks for:

```
  Lip(Φ_t) + Lip(Φ_{−t}) ≤ C_L (1 + |t|),        C_L = flowCL h P Ω U tau.
```

Both admissible constants are `flowLipschitzBound … t` (`lipschitzWith_literalFlow`), and the
sum estimate is `flowLipschitzBound_add_neg_le`; `1 ≤ flowCL` is `one_le_flowCL`
(both in `Flow/PlaneFlowLipschitz.lean`). -/
theorem exists_lipschitzWith_literalFlow (htau : 0 ≤ tau) :
    ∀ t : ℝ, ∃ L₁ L₂ : NNReal,
      LipschitzWith L₁ (literalFlow h P angularSpeed axialSpeed tau t) ∧
        LipschitzWith L₂ (literalFlow h P angularSpeed axialSpeed tau (-t)) ∧
          (L₁ : ℝ) + (L₂ : ℝ) ≤ flowCL h P angularSpeed axialSpeed tau * (1 + |t|) := by
  intro t
  refine ⟨flowLipschitzBoundNN h P angularSpeed axialSpeed tau t,
    flowLipschitzBoundNN h P angularSpeed axialSpeed tau (-t),
    lipschitzWith_literalFlow h P angularSpeed axialSpeed tau htau t,
    lipschitzWith_literalFlow h P angularSpeed axialSpeed tau htau (-t), ?_⟩
  rw [coe_flowLipschitzBoundNN h P angularSpeed axialSpeed tau htau,
    coe_flowLipschitzBoundNN h P angularSpeed axialSpeed tau htau]
  exact flowLipschitzBound_add_neg_le h P angularSpeed axialSpeed tau htau t

end ScaleFamily.TorusCellPlacement

end

end FastDynamo
