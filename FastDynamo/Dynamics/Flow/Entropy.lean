/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Dynamics.Flow.TorusFlow
public import FastDynamo.Analysis.EntropyCriterion

/-!
# Zero topological entropy of the explicit particle flow

`prop:particle-flow` of the paper (in particular the display `h_top(Φ_t) = 0` of its statement)
asserts that every time map of the particle flow of the fast-dynamo velocity has vanishing
topological entropy.  This module carries out the last paragraph of its proof: the power rule and
the Lipschitz entropy bound of [HasselblattKatok02, Section 2.5f(3) and Proposition 2.5.5],
applied to `eq:linear-flow-lipschitz`, give for every `s ∈ ℝ` and every `m ≥ 1`

```
  m h_top(Φ_s) = h_top(Φ_{m s}) ≤ 3 log (C_L (1 + m |s|)),
```

and dividing by `m` and letting `m → ∞` gives `h_top(Φ_s) = 0`.

The two quoted facts are `coverEntropy_iterate` and `coverEntropy_le_three_mul_log` of
`FastDynamo/Analysis/EntropyCriterion.lean`; `Φ_s^m = Φ_{m s}` is `literalFlow_iterate` and the
constant `C_L` is `flowCL` (`FastDynamo/Dynamics/Flow/PlaneFlowLipschitz.lean`).

## Main declarations

* `natCast_mul_coverEntropy_literalFlow` — `m h_top(Φ_s) = h_top(Φ_{m s})`;
* `coverEntropy_literalFlow_le` — `h_top(Φ_t) ≤ 3 log (C_L (1 + |t|))`;
* `coverEntropy_literalFlow_eq_zero` — `Dynamics.coverEntropy (Φ_t) Set.univ = 0`;
* `hasZeroTopologicalEntropy_literalFlow` — the same fact through the predicate of
  `FastDynamo/Dynamics/ParticleFlow.lean`;
* `forall_hasZeroTopologicalEntropy_literalFlow` — the entropy clause of
  `FastDynamo.MainLagrangianClauses` (`FastDynamo/Dynamics/ParticleFlow.lean`) verbatim.

## The notion of entropy

`FastDynamo.HasZeroTopologicalEntropy F` unfolds to `Dynamics.coverEntropy F Set.univ = 0`, the
vanishing of Mathlib's entropy computed from dynamical covers.  The paper refers to
[HasselblattKatok02, Section 2.5e] for the entropy of a continuous self-map of a compact metric
space (§1.2).  On such a space cover entropy is the entropy computed from separated sets, by
Mathlib's `Dynamics.coverEntropy_eq_iSup_netEntropyEntourage`.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open scoped NNReal

namespace ScaleFamily.TorusCellPlacement

variable {p : LocalSeedParameters} {r : ScaleRatios p}
variable (h : PonomarenkoSmoothingWidth)
variable (P : TorusCellPlacement (r := r) (1 + (h : ℝ)))
variable (angularSpeed axialSpeed tau : ℝ)

/-- **The power rule along the flow**: `m h_top(Φ_s) = h_top(Φ_{m s})` for `m ≥ 1`.  The time map
`Φ_s` is Lipschitz, hence uniformly continuous, and `Φ_s^m = Φ_{m s}`. -/
theorem natCast_mul_coverEntropy_literalFlow (htau : 0 ≤ tau) (s : ℝ) {m : ℕ} (hm : m ≠ 0) :
    m * Dynamics.coverEntropy (literalFlow h P angularSpeed axialSpeed tau s) Set.univ =
      Dynamics.coverEntropy (literalFlow h P angularSpeed axialSpeed tau (m * s)) Set.univ := by
  rw [← literalFlow_iterate, coverEntropy_iterate
    (lipschitzWith_literalFlow h P angularSpeed axialSpeed tau htau s).uniformContinuous _ hm]

/-- **The entropy bound from `eq:linear-flow-lipschitz`**:
`h_top(Φ_t) ≤ 3 log (C_L (1 + |t|))`. -/
theorem coverEntropy_literalFlow_le (htau : 0 ≤ tau) (t : ℝ) :
    Dynamics.coverEntropy (literalFlow h P angularSpeed axialSpeed tau t) Set.univ ≤
      ((3 * Real.log (flowCL h P angularSpeed axialSpeed tau * (1 + |t|)) : ℝ) : EReal) := by
  have hcoe := coe_flowLipschitzBoundNN h P angularSpeed axialSpeed tau htau t
  have hone : 1 ≤ flowLipschitzBoundNN h P angularSpeed axialSpeed tau t := by
    rw [← NNReal.coe_le_coe, hcoe, NNReal.coe_one]
    exact one_le_flowLipschitzBound h P angularSpeed axialSpeed tau htau t
  refine (coverEntropy_le_three_mul_log hone
    (lipschitzWith_literalFlow h P angularSpeed axialSpeed tau htau t)).trans ?_
  rw [EReal.coe_le_coe_iff, hcoe]
  have hpos : 0 < flowLipschitzBound h P angularSpeed axialSpeed tau t :=
    lt_of_lt_of_le one_pos (one_le_flowLipschitzBound h P angularSpeed axialSpeed tau htau t)
  gcongr
  exact flowLipschitzBound_le_flowCL_mul h P angularSpeed axialSpeed tau htau t

/-- **Vanishing topological entropy of every time map** (the entropy clause of
`prop:particle-flow`): `Dynamics.coverEntropy (Φ_t) Set.univ = 0` for every `t : ℝ`.

The proof is the paper's: `m h_top(Φ_t) = h_top(Φ_{m t}) ≤ 3 log (C_L (1 + m |t|))` for every
`m ≥ 1`, divided by `m` with `m → ∞`. -/
theorem coverEntropy_literalFlow_eq_zero (htau : 0 ≤ tau) (t : ℝ) :
    Dynamics.coverEntropy (literalFlow h P angularSpeed axialSpeed tau t) Set.univ = 0 := by
  refine coverEntropy_eq_zero_of_mul_le_log (Dynamics.coverEntropy_nonneg _ Set.univ_nonempty)
    (flowCL_pos h P angularSpeed axialSpeed tau htau) (abs_nonneg t) fun m hm ↦ ?_
  rw [natCast_mul_coverEntropy_literalFlow h P angularSpeed axialSpeed tau htau t hm]
  refine (coverEntropy_literalFlow_le h P angularSpeed axialSpeed tau htau (m * t)).trans_eq ?_
  rw [abs_mul, Nat.abs_cast]

/-- **Zero topological entropy of every time map**, in the vocabulary of
`FastDynamo.HasZeroTopologicalEntropy` (`FastDynamo/Dynamics/ParticleFlow.lean`):
`h_top(Φ_t) = 0` of `prop:particle-flow`. -/
theorem hasZeroTopologicalEntropy_literalFlow (htau : 0 ≤ tau) (t : ℝ) :
    HasZeroTopologicalEntropy (literalFlow h P angularSpeed axialSpeed tau t) :=
  coverEntropy_literalFlow_eq_zero h P angularSpeed axialSpeed tau htau t

/-- **The entropy clause of `FastDynamo.MainLagrangianClauses`**
(`FastDynamo/Dynamics/ParticleFlow.lean`), verbatim: `∀ t, HasZeroTopologicalEntropy (Φ t)` at
`Φ = literalFlow h P angularSpeed axialSpeed tau`.

This is the form used in the assembly of the main theorem; it needs `0 ≤ tau`, which the main
parameter choice supplies (`mainParameterChoice.tau_nonneg`). -/
theorem forall_hasZeroTopologicalEntropy_literalFlow (htau : 0 ≤ tau) :
    ∀ t : ℝ, HasZeroTopologicalEntropy (literalFlow h P angularSpeed axialSpeed tau t) :=
  fun t => hasZeroTopologicalEntropy_literalFlow h P angularSpeed axialSpeed tau htau t

end ScaleFamily.TorusCellPlacement

end

end FastDynamo
