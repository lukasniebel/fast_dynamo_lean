/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Dynamics.Flow.MeasurePreserving
public import FastDynamo.Dynamics.Flow.FlowDerivative
public import FastDynamo.Dynamics.Flow.ParticleFlowUniqueness

/-!
# The Cauchy transport operator of the ideal induction equation

The paper defines the ideal induction solution group, in the proof of `cor:ideal-growth`, by
the **Cauchy formula** `eq:ideal-cauchy-formula`

```
  (𝒯₀(t) B)(Φ_t(a)) = DΦ_t(a) B(a)        for almost every a,
```

which, read at `x = Φ_t(a)` rather than at `a`, is the pointwise multiplier

```
  (𝒯₀(t) B)(x) = DΦ_t(Φ_{-t}(x)) · B(Φ_{-t}(x)).
```

`FastDynamo/Dynamics/Flow/PeriodizedFlowSymbol.lean` builds that operator generically over a
`PeriodizedPlaneFlowData`: the **symbol** is the complexified derivative flow read at the
pre-image `Φ_{-t}(x)`, the transport is pointwise multiplication by its `L^∞` class composed with
the measure-preserving substitution `B ↦ B ∘ Φ_{-t}`, and the group law
`𝒯₀(s + t) = 𝒯₀(s) 𝒯₀(t)` is the chain rule of the symbol.  This module reads
those off at `fullFlowData`.

## The operator bound

`‖𝒯₀(t)B‖₂ ≤ Lip(Φ_t) ‖B‖₂` (the display after `eq:ideal-cauchy-formula`) follows, as in the
paper, from `‖DΦ_t‖ ≤ Lip(Φ_t)` at every point and the preservation of the measure.  The paper's
`Lip` refers to the flat, Euclidean metric; the Lipschitz constant of the periodic lift
`literalFlowLift … t` on Euclidean `ℝ³` gives the inequality with no factor
(`norm_idealTransport_apply_le_of_lipschitzWith_lift`).  `Torus 3` carries the supremum metric,
so an admissible constant `K` of `literalFlow … t` itself gives `√3 K`
(`norm_idealTransport_apply_le_of_lipschitzWith`), `√3` being the ratio of the two norms of
`ℝ³`.  At the constant of `prop:particle-flow` (`lipschitzWith_literalFlow`) this is
`norm_idealTransport_apply_le`, with `flowDerivativeBound … t = 4 (1 + |t| · slope)`.

## Contents

* `IsLiteralTorusLift.opNorm_le_of_lipschitzWith`, `opNorm_flowFDeriv_le_of_lipschitzWith_lift`,
  `opNorm_flowFDeriv_le_of_lipschitzWith` — `‖DΦ_t‖ ≤ Lip(Φ_t)`.
* `idealSymbol`, `norm_idealSymbol_le`, `memLp_idealSymbol` — the operator-valued symbol
  `DΦ_t ∘ Φ_{-t}`, its uniform bound and its membership in `L^∞(T³; ℂ³ →L[ℂ] ℂ³)`; the symbol is
  discontinuous at the accumulation circle, so the transport multiplies by its `L^∞` class
  through `operatorMulL2` (`FastDynamo/Analysis/BoundedOperatorMultiplier.lean`).
* `idealTransport` — the transport operator on `LiteralC3L2 = L²(T³; ℂ³)`, with its almost
  everywhere representative `idealTransport_coe_ae` and the group laws `idealTransport_zero`,
  `idealTransport_add`.
* `norm_idealTransport_apply_le` and its general forms — the upper bound of
  `eq:ideal-group-growth`, per datum.
* `idealTransport_cauchy` — the Cauchy formula in exactly the shape of the `cauchy` clause of
  `IsIdealInductionGroup` (`FastDynamo/Dynamics/ParticleFlow.lean`), stated on the whole of
  `LiteralC3L2`; the solenoidal subspace is imposed later.
* `norm_le_mul_norm_idealTransport` — the lower bound, per datum, from the upper bound at `-t`
  and `𝒯₀(-t)𝒯₀(t) = id`.

## The essential boundedness hypothesis

The Lipschitz bound of `prop:particle-flow` (`lipschitzWith_literalFlow`) carries the hypothesis
`0 ≤ tau` of the axial profile, so `MemLp (idealSymbol … t) ∞ volume` is available only under
`htau : 0 ≤ tau`.  The operator `idealTransport … t` must nevertheless be a plain function of the
time, because every later module states its results about `idealTransport … t` itself; the generic
`PeriodizedPlaneFlowData.symbolLInf` is therefore defined by a case distinction on that `MemLp`
hypothesis, and the almost everywhere identification — hence `idealTransport_coe_ae`,
`idealTransport_add` and the two bounds — carries `htau`.  Only `idealTransport_zero` has no
hypothesis: at `t = 0` the symbol is the identity, which is essentially bounded for free.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

/-! ## The derivative of a lift is bounded by the Lipschitz constant -/

/-- The Euclidean norm of a vector of `ℝ³` is at most `√3` times its supremum norm. -/
theorem norm_le_sqrt_three_mul_of_forall_abs_le {a : R3} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j, |a j| ≤ C) : ‖a‖ ≤ √3 * C := by
  rw [EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (h j) 2)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq hC]

/-- **`‖DF‖ ≤ Lip(F)` for a self-map of `Torus 3`.**  If `F` is `K`-Lipschitz for the supremum
metric of `Torus 3`, the derivative of a periodic lift of `F` has Euclidean operator norm at most
`√3 K`: near a point the quotient `ℝ³ → T³` is an isometry in every coordinate. -/
theorem IsLiteralTorusLift.opNorm_le_of_lipschitzWith {F : Torus 3 → Torus 3} {L : R3 → R3}
    (hL : IsLiteralTorusLift F L) {K : ℝ≥0} (hK : LipschitzWith K F) {D : R3 →L[ℝ] R3} {a : R3}
    (hD : HasFDerivAt L D a) : ‖D‖ ≤ √3 * K := by
  refine hD.le_of_lip' (by positivity) ?_
  have hnear : ∀ᶠ b in 𝓝 a, ‖L b - L a‖ < 1 / 2 := by
    have := hD.continuousAt.sub (continuousAt_const (y := L a))
    simpa using this.norm.eventually_lt_const (by simp)
  filter_upwards [hnear] with b hb
  rw [mul_assoc]
  refine norm_le_sqrt_three_mul_of_forall_abs_le (by positivity) fun j ↦ ?_
  have hj : |(L b - L a) j| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_one]
    exact ((PiLp.norm_apply_le (L b - L a) j).trans_lt hb).le
  have hdist : |(L b - L a) j| = dist (F (literalTorusPoint b) j) (F (literalTorusPoint a) j) := by
    rw [← (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 hj, hL b, hL a, dist_eq_norm]
    rfl
  rw [hdist]
  calc _ ≤ dist (F (literalTorusPoint b)) (F (literalTorusPoint a)) := dist_le_pi_dist _ _ j
    _ ≤ K * dist (literalTorusPoint b) (literalTorusPoint a) := hK.dist_le_mul _ _
    _ ≤ K * ‖b - a‖ := by
      gcongr
      simpa [dist_eq_norm] using lipschitzWith_literalTorusPoint.dist_le_mul b a

namespace ScaleFamily.TorusCellPlacement

variable {p : LocalSeedParameters} {r : ScaleRatios p}
variable (h : PonomarenkoSmoothingWidth)
variable (P : TorusCellPlacement (r := r) (1 + (h : ℝ)))
variable (angularSpeed axialSpeed tau : ℝ)

/-! ## `‖DΦ_t‖ ≤ Lip(Φ_t)` -/

/-- **`‖DΦ_t‖ ≤ Lip(Φ_t)`** at every point, for a Lipschitz constant of the periodic lift of
`Φ_t` on Euclidean `ℝ³` (the flat metric of the paper). -/
theorem opNorm_flowFDeriv_le_of_lipschitzWith_lift {K : ℝ≥0} {t : ℝ}
    (hK : LipschitzWith K (literalFlowLift h P angularSpeed axialSpeed tau t)) (x : Torus 3) :
    ‖flowFDeriv h P angularSpeed axialSpeed tau t x‖ ≤ K := by
  obtain ⟨a, rfl⟩ := literalTorusPoint_surjective x
  exact (hasFDerivAt_literalFlowLift h P angularSpeed axialSpeed tau t a).le_of_lipschitz hK

/-- **`‖DΦ_t‖ ≤ √3 Lip(Φ_t)`** at every point, for a Lipschitz constant of `Φ_t` in the supremum
metric of `Torus 3`. -/
theorem opNorm_flowFDeriv_le_of_lipschitzWith {K : ℝ≥0} {t : ℝ}
    (hK : LipschitzWith K (literalFlow h P angularSpeed axialSpeed tau t)) (x : Torus 3) :
    ‖flowFDeriv h P angularSpeed axialSpeed tau t x‖ ≤ √3 * K := by
  obtain ⟨a, rfl⟩ := literalTorusPoint_surjective x
  exact (isLiteralTorusLift_literalFlow h P angularSpeed axialSpeed
    tau t).opNorm_le_of_lipschitzWith hK
      (hasFDerivAt_literalFlowLift h P angularSpeed axialSpeed tau t a)

/-- `‖DΦ_t‖ ≤ flowDerivativeBound … t` at every point, from the Lipschitz constant
`flowLipschitzBound … t` of `prop:particle-flow` and `√3 ≤ 2`. -/
theorem opNorm_flowFDeriv_le (htau : 0 ≤ tau) (t : ℝ) (x : Torus 3) :
    ‖flowFDeriv h P angularSpeed axialSpeed tau t x‖ ≤
      flowDerivativeBound h P angularSpeed axialSpeed tau t := by
  refine (opNorm_flowFDeriv_le_of_lipschitzWith h P angularSpeed axialSpeed tau
    (lipschitzWith_literalFlow h P angularSpeed axialSpeed tau htau t) x).trans ?_
  rw [coe_flowLipschitzBoundNN h P angularSpeed axialSpeed tau htau, flowDerivativeBound]
  refine mul_le_mul_of_nonneg_right ?_
    (flowLipschitzBound_nonneg h P angularSpeed axialSpeed tau htau t)
  exact (Real.sqrt_le_sqrt (by norm_num : (3 : ℝ) ≤ 2 ^ 2)).trans_eq
    (Real.sqrt_sq (by norm_num))

/-! ## The symbol of the Cauchy transport -/

/-- **The symbol of the Cauchy transport** (`eq:ideal-cauchy-formula`): the
complexified derivative flow `DΦ_t ⊗ ℂ` read at the pre-image `Φ_{-t}(x)`, so that the Cauchy
formula `(𝒯₀(t)B)(Φ_t a) = DΦ_t(a) B(a)` becomes the pointwise multiplier
`(𝒯₀(t)B)(x) = idealSymbol … t x (B (Φ_{-t} x))`. -/
abbrev idealSymbol (t : ℝ) (x : Torus 3) : C3 →L[ℂ] C3 :=
  (fullFlowData h P angularSpeed axialSpeed tau).symbol t x

/-- The symbol is the complexified derivative flow read at the pre-image. -/
theorem idealSymbol_eq (t : ℝ) (x : Torus 3) :
    idealSymbol h P angularSpeed axialSpeed tau t x =
      flowFDerivC h P angularSpeed axialSpeed tau t
        (literalFlow h P angularSpeed axialSpeed tau (-t) x) := rfl

/-- A bound for `DΦ_t` at every point bounds the symbol at every point: the complexification does
not increase the operator norm. -/
theorem norm_idealSymbol_le_of_forall_opNorm_le {C t : ℝ}
    (hC : ∀ a : Torus 3, ‖flowFDeriv h P angularSpeed axialSpeed tau t a‖ ≤ C) (x : Torus 3) :
    ‖idealSymbol h P angularSpeed axialSpeed tau t x‖ ≤ C :=
  (opNorm_r3Complexify_le _).trans (hC _)

/-- **The uniform bound on the symbol**: the symbol is bounded by
`flowDerivativeBound … t = 4 (1 + |t| · flowLipschitzSlope …)` at every point. -/
theorem norm_idealSymbol_le (htau : 0 ≤ tau) (t : ℝ) (x : Torus 3) :
    ‖idealSymbol h P angularSpeed axialSpeed tau t x‖ ≤
      flowDerivativeBound h P angularSpeed axialSpeed tau t :=
  norm_idealSymbol_le_of_forall_opNorm_le h P angularSpeed axialSpeed tau
    (opNorm_flowFDeriv_le h P angularSpeed axialSpeed tau htau t) x

/-- The symbol is essentially bounded, so it defines a class in `L^∞(T³; ℂ³ →L[ℂ] ℂ³)`. -/
theorem memLp_idealSymbol (htau : 0 ≤ tau) (t : ℝ) :
    MemLp (idealSymbol h P angularSpeed axialSpeed tau t) ∞ (volume : Measure (Torus 3)) :=
  (fullFlowData h P angularSpeed axialSpeed tau).memLp_symbol_of_bound
    (norm_idealSymbol_le h P angularSpeed axialSpeed tau htau t)

/-! ## The transport operator -/

/-- **The Cauchy transport operator `𝒯₀(t)` on `L²(T³; ℂ³)`** (`eq:ideal-cauchy-formula`):
pointwise multiplication by the `L^∞` symbol `DΦ_t(Φ_{-t} ·)`, composed with the
measure-preserving substitution `B ↦ B ∘ Φ_{-t}`.  The restriction to the solenoidal subspace is
imposed by `idealGroup` (`FastDynamo/Dynamics/Ideal/SolenoidalInvariance.lean`). -/
abbrev idealTransport (t : ℝ) : LiteralC3L2 →L[ℂ] LiteralC3L2 :=
  (fullFlowData h P angularSpeed axialSpeed tau).transport t

/-- **The almost everywhere representative of the Cauchy transport**:
`(𝒯₀(t)B)(x) = DΦ_t(Φ_{-t} x) B(Φ_{-t} x)` for almost every `x`. -/
theorem idealTransport_coe_ae (htau : 0 ≤ tau) (t : ℝ) (B : LiteralC3L2) :
    (idealTransport h P angularSpeed axialSpeed tau t B : Torus 3 → C3) =ᵐ[volume]
      fun x ↦ idealSymbol h P angularSpeed axialSpeed tau t x
        ((B : Torus 3 → C3) (literalFlow h P angularSpeed axialSpeed tau (-t) x)) :=
  (fullFlowData h P angularSpeed axialSpeed tau).transport_coe_ae
    (memLp_idealSymbol h P angularSpeed axialSpeed tau htau t) B

/-- The operator bound from a pointwise bound of `DΦ_t`: the substitution `x = Φ_t(a)` preserves
the measure. -/
theorem norm_idealTransport_apply_le_of_forall_opNorm_le {C t : ℝ}
    (hC : ∀ a : Torus 3, ‖flowFDeriv h P angularSpeed axialSpeed tau t a‖ ≤ C) (B : LiteralC3L2) :
    ‖idealTransport h P angularSpeed axialSpeed tau t B‖ ≤ C * ‖B‖ :=
  (fullFlowData h P angularSpeed axialSpeed tau).norm_transport_apply_le
    ((norm_nonneg _).trans (hC 0))
    (norm_idealSymbol_le_of_forall_opNorm_le h P angularSpeed axialSpeed tau hC) B

/-- **`‖𝒯₀(t)B‖₂ ≤ Lip(Φ_t) ‖B‖₂`** (the display after `eq:ideal-cauchy-formula`), for a
Lipschitz constant of the periodic lift of `Φ_t` on Euclidean `ℝ³`. -/
theorem norm_idealTransport_apply_le_of_lipschitzWith_lift {K : ℝ≥0} {t : ℝ}
    (hK : LipschitzWith K (literalFlowLift h P angularSpeed axialSpeed tau t)) (B : LiteralC3L2) :
    ‖idealTransport h P angularSpeed axialSpeed tau t B‖ ≤ K * ‖B‖ :=
  norm_idealTransport_apply_le_of_forall_opNorm_le h P angularSpeed axialSpeed tau
    (opNorm_flowFDeriv_le_of_lipschitzWith_lift h P angularSpeed axialSpeed tau hK) B

/-- **`‖𝒯₀(t)B‖₂ ≤ √3 Lip(Φ_t) ‖B‖₂`** (the display after `eq:ideal-cauchy-formula`), for a
Lipschitz constant of `Φ_t` in the supremum metric of `Torus 3`. -/
theorem norm_idealTransport_apply_le_of_lipschitzWith {K : ℝ≥0} {t : ℝ}
    (hK : LipschitzWith K (literalFlow h P angularSpeed axialSpeed tau t)) (B : LiteralC3L2) :
    ‖idealTransport h P angularSpeed axialSpeed tau t B‖ ≤ √3 * K * ‖B‖ :=
  norm_idealTransport_apply_le_of_forall_opNorm_le h P angularSpeed axialSpeed tau
    (opNorm_flowFDeriv_le_of_lipschitzWith h P angularSpeed axialSpeed tau hK) B

/-- **The per-datum upper bound** `‖𝒯₀(t)B‖₂ ≤ C(1 + |t|) ‖B‖₂`: the operator bound
`‖𝒯₀(t)B‖₂ ≤ Lip(Φ_t) ‖B‖₂` at the Lipschitz constant of `prop:particle-flow`. -/
theorem norm_idealTransport_apply_le (htau : 0 ≤ tau) (t : ℝ) (B : LiteralC3L2) :
    ‖idealTransport h P angularSpeed axialSpeed tau t B‖ ≤
      flowDerivativeBound h P angularSpeed axialSpeed tau t * ‖B‖ :=
  norm_idealTransport_apply_le_of_forall_opNorm_le h P angularSpeed axialSpeed tau
    (opNorm_flowFDeriv_le h P angularSpeed axialSpeed tau htau t) B

/-- **The identity at time zero**: `𝒯₀(0) = id`.  No hypothesis on `tau` is needed. -/
theorem idealTransport_zero :
    idealTransport h P angularSpeed axialSpeed tau 0 = ContinuousLinearMap.id ℂ LiteralC3L2 :=
  (fullFlowData h P angularSpeed axialSpeed tau).transport_zero

/-- **The group law** `𝒯₀(s + t) = 𝒯₀(s) 𝒯₀(t)` (the proof of `cor:ideal-growth`), from the
cocycle identity of the symbol and the flow law. -/
theorem idealTransport_add (htau : 0 ≤ tau) (s t : ℝ) :
    idealTransport h P angularSpeed axialSpeed tau (s + t) =
      (idealTransport h P angularSpeed axialSpeed tau s).comp
        (idealTransport h P angularSpeed axialSpeed tau t) :=
  (fullFlowData h P angularSpeed axialSpeed tau).transport_add
    (memLp_idealSymbol h P angularSpeed axialSpeed tau htau s)
    (memLp_idealSymbol h P angularSpeed axialSpeed tau htau t)
    (memLp_idealSymbol h P angularSpeed axialSpeed tau htau (s + t))

/-! ## The Cauchy clause and the per-datum lower bound -/

/-- **The Cauchy formula in the shape of the `cauchy` clause of `IsIdealInductionGroup`**
(`FastDynamo/Dynamics/ParticleFlow.lean`, `eq:ideal-cauchy-formula`): for almost
every `a` and every coordinate `i`,

```
  (𝒯₀(t)B)(Φ_t a)ᵢ = ∑ⱼ (DΦ_t(a) e_j)ᵢ B(a)ⱼ .
```

It is stated on the whole of `LiteralC3L2`; the assembly restricts it to the solenoidal
subspace. -/
theorem idealTransport_cauchy (htau : 0 ≤ tau) (t : ℝ) (B : LiteralC3L2) :
    ∀ᵐ a : Torus 3, ∀ i : Fin 3,
      (idealTransport h P angularSpeed axialSpeed tau t B : Torus 3 → C3)
          (literalFlow h P angularSpeed axialSpeed tau t a) i =
        ∑ j : Fin 3, ((flowFDeriv h P angularSpeed axialSpeed tau t a
            (EuclideanSpace.single j (1 : ℝ)) i : ℝ) : ℂ) * (B : Torus 3 → C3) a j :=
  (fullFlowData h P angularSpeed axialSpeed tau).transport_cauchy
    (memLp_idealSymbol h P angularSpeed axialSpeed tau htau t) B

/-- `𝒯₀(-t) 𝒯₀(t) = id` (the proof of `cor:ideal-growth`), per datum. -/
theorem idealTransport_neg_idealTransport (htau : 0 ≤ tau) (t : ℝ) (B : LiteralC3L2) :
    idealTransport h P angularSpeed axialSpeed tau (-t)
      (idealTransport h P angularSpeed axialSpeed tau t B) = B :=
  (fullFlowData h P angularSpeed axialSpeed tau).transport_neg_transport
    (memLp_idealSymbol h P angularSpeed axialSpeed tau htau t)
    (memLp_idealSymbol h P angularSpeed axialSpeed tau htau (-t)) B

/-- **The per-datum lower bound** of `cor:ideal-growth` (proved in the last step of its
proof): `‖B‖₂ = ‖𝒯₀(-t)𝒯₀(t)B‖₂ ≤ C(1 + |t|) ‖𝒯₀(t)B‖₂`, the upper bound at the time `-t`. -/
theorem norm_le_mul_norm_idealTransport (htau : 0 ≤ tau) (t : ℝ) (B : LiteralC3L2) :
    ‖B‖ ≤ flowDerivativeBound h P angularSpeed axialSpeed tau (-t) *
      ‖idealTransport h P angularSpeed axialSpeed tau t B‖ := by
  conv_lhs => rw [← idealTransport_neg_idealTransport h P angularSpeed axialSpeed tau htau t B]
  exact norm_idealTransport_apply_le h P angularSpeed axialSpeed tau htau (-t) _

end ScaleFamily.TorusCellPlacement

end

end FastDynamo
