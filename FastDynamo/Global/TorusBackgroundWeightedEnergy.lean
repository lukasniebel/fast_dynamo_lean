/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Analysis.TransverseLocalizedNorm
public import FastDynamo.Global.HorizontalTransportSkewness

/-!
# The weighted energy estimate for the background operator

This module proves `eq:background-coercivity`, the
analytic core of `prop:background-resolvent`, for the
**two-component** horizontal operator `A^bg_{ε,n} = horizontalInductionOperator u ε K` of
`eq:background-operator`, together with its two
immediate consequences: injectivity of the pencil `z - A^bg` and the a-priori bound
`‖h‖ + √ε‖∇_⊥h‖ ≤ C‖(z - A^bg)h‖` (`eq:bg-resolvent`).

Notation local to this module: `w = (u^bg_n)_⊥`, `a = (u^bg_n)_3` and `k_n = 2πK_n` (the paper
writes these expressions out).

Everything is stated for an arbitrary real periodic `W^{1,∞}` velocity `u`, an arbitrary
scalar multiplier `β` and an arbitrary measurable "core" set `S`, with the paper's
coefficient estimates as explicit hypotheses:

* `|β_n| ≤ 1` and a bound on `ε‖∇β_n‖_∞²` — `eq:background-multiplier-bounds`;
* the pointwise phase bound `β_n(Im ζ + τ(s_n - 1)) ≥ (τc_q²/2)1_S - M²/(2τ)` —
  `eq:background-phase-positive`;
* `|β_n w| ≤ C√ε 1_S`, `|∇_⊥ w| ≤ C 1_S` and `|k_n β_n Σ_{m≠n}(u_m^loc)_3| ≤ C 1_S` —
  `eq:background-local-coefficients`.

`Global/TorusBackgroundVelocity.lean` and `Global/TorusBackgroundMultiplier.lean` discharge
those hypotheses for the concrete placed velocity and multiplier.

The weighted test field is used **only** as an a-priori estimate at
`H²`, so no Lax–Milgram, no `H¹` form domain and no periodic elliptic regularity is needed.
As in the paper, the resolvent itself is obtained downstream from injectivity plus Fredholm
index zero (`lem:torus-sector-basic`,
`Operator/HorizontalSectorBasic.pencilFredholmIndexZeroOn_horizontalInductionOperator`).

## The proof

With `ζ = z + iτ` and `k_n a = τ s_n + k_n Σ_{m≠n}(u_m^loc)_3` the pairing splits as

`Re⟨(z - A^bg)h, (1 + iβ_n)h⟩ = I₁ + I₂ + I₃ + I₄`   (`eq:background-testing`),

which is `re_inner_weightedTransverseState_horizontalInductionPencil_eq`:

* `I₁ = ε Re⟨∇_⊥h, ∇_⊥((1 + iβ_n)h)⟩`, `backgroundTestingDiffusion`;
* `I₂ = ∫ [Re ζ + ε k_n² + β_n(Im ζ + τ(s_n - 1))]|h|²`, `backgroundTestingPhase`;
* `I₃ = Re⟨w·∇_⊥h, iβ_n h⟩`, `backgroundTestingTransport`; the part of the transport term without
  the factor `β_n` has zero real part because `Div_⊥ w = 0`;
* `I₄ = -Re⟨(h·∇_⊥)w, (1 + iβ_n)h⟩ + k_n ∫ β_n Σ_{m≠n}(u_m^loc)_3 |h|²`,
  `backgroundTestingLocal`.

The four terms are estimated one after the other and added
(`re_inner_weightedTransverseState_horizontalInductionPencil_ge`, `eq:background-coercivity`).
The constants are explicit: `C₀ = 2C_w² + 4C_s + C_a`.  The nonnegative term `ε k_n² ‖h‖₂²` of
`I₂` is kept in the lower bound.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open MeasureTheory
open scoped ENNReal

/-! ## Paired multipliers as integrals -/

section Zeroth

variable {ι : Type*} [Fintype ι]

/-- Pointwise form of the pairing of two scalar multiples of the same field. -/
private theorem re_inner_smul_smul_point (c d : ℂ) (v : EuclideanSpace ℂ ι) :
    (inner ℂ (c • v) (d • v) : ℂ).re = ((starRingEnd ℂ) c * d).re * ‖v‖ ^ 2 := by
  have h : (inner ℂ v v : ℂ) = ((‖v‖ : ℝ) : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K v
  rw [inner_smul_left, inner_smul_right, h, ← Complex.ofReal_pow, ← mul_assoc,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **The paired multiplier as an integral**: `Re ⟨a f, b f⟩ = ∫ Re(conj a · b) |f|²`. -/
theorem re_inner_scalarVectorMulTransverseVec_pair_eq_integral
    (a b : TransverseScalarLInf) (f : TransverseVecL2 ι) :
    (inner ℂ (scalarVectorMulTransverseVec ι a f)
        (scalarVectorMulTransverseVec ι b f)).re =
      ∫ x, ((starRingEnd ℂ) (a x) * b x).re * ‖f x‖ ^ 2 ∂transverseMeasure := by
  rw [re_inner_transverseVecL2_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [scalarVectorMulTransverseVec_coe_ae a f,
    scalarVectorMulTransverseVec_coe_ae b f] with x ha hb
  rw [ha, hb]
  exact re_inner_smul_smul_point (a x) (b x) _

/-- The integrand of the paired multiplier is integrable. -/
theorem integrable_re_scalarVectorMulTransverseVec_pair
    (a b : TransverseScalarLInf) (f : TransverseVecL2 ι) :
    Integrable (fun x ↦ ((starRingEnd ℂ) (a x) * b x).re * ‖f x‖ ^ 2)
      transverseMeasure := by
  refine ((L2.integrable_inner (𝕜 := ℂ) (scalarVectorMulTransverseVec ι a f)
    (scalarVectorMulTransverseVec ι b f)).re).congr ?_
  filter_upwards [scalarVectorMulTransverseVec_coe_ae a f,
    scalarVectorMulTransverseVec_coe_ae b f] with x ha hb
  rw [ha, hb]
  exact re_inner_smul_smul_point (a x) (b x) _

/-- For a real multiplier `β`, `Re(conj β · a) = (Re β)(Re a)` almost everywhere. -/
theorem TransverseScalarW1Inf.re_conj_value_mul (β : TransverseScalarW1Inf)
    (a : TransverseScalarLInf) :
    ∀ᵐ x ∂transverseMeasure,
      ((starRingEnd ℂ) (β.value x) * a x).re = (β.value x).re * (a x).re := by
  filter_upwards [β.value_isReal] with x hx
  have him : (β.value x).im = 0 := Complex.conj_eq_iff_im.mp hx
  simp [Complex.mul_re, him]

end Zeroth

/-! ## `eq:background-coercivity` -/

section Coercivity

variable {ι : Type*} [Fintype ι]

/-- The localised norm of the weighted test field is at most twice that of the field. -/
theorem transverseLocalizedNorm_weightedTransverseState_le
    {S : Set TransverseTorus} (hS : MeasurableSet S)
    (β : TransverseScalarW1Inf) (hβ : ‖β.value‖ ≤ 1) (h : TransverseVecH2 ι) :
    transverseLocalizedNorm S hS (weightedTransverseState β h) ≤
      2 * transverseLocalizedNorm S hS (transverseH2Embedding h) := by
  have hcomm := l2MeasurableSetRestriction_scalarVectorMulTransverseVec (ι := ι)
    S hS β.value (transverseH2Embedding h)
  have key : ‖l2MeasurableSetRestriction (E := EuclideanSpace ℂ ι) transverseMeasure S hS
      (weightedTransverseState β h)‖ ≤
      2 * ‖l2MeasurableSetRestriction (E := EuclideanSpace ℂ ι) transverseMeasure S hS
        (transverseH2Embedding h)‖ := by
    rw [weightedTransverseState, map_add, map_smul, hcomm]
    refine le_trans (norm_add_le _ _) ?_
    have h1 : ‖Complex.I • scalarVectorMulTransverseVec ι β.value
        (l2MeasurableSetRestriction (E := EuclideanSpace ℂ ι) transverseMeasure S hS
          (transverseH2Embedding h))‖ ≤
        ‖l2MeasurableSetRestriction (E := EuclideanSpace ℂ ι) transverseMeasure S hS
          (transverseH2Embedding h)‖ := by
      rw [norm_smul, Complex.norm_I, one_mul]
      refine le_trans (norm_scalarVectorMulTransverseVec_apply_le _ _) ?_
      nlinarith [norm_nonneg (l2MeasurableSetRestriction (E := EuclideanSpace ℂ ι)
        transverseMeasure S hS (transverseH2Embedding h)), hβ]
    linarith
  exact key

/-- A vector coefficient dominated by `C 1_S` produces an output supported in `S`. -/
theorem vectorScalarMulTransverseVec_ae_zero_off
    {S : Set TransverseTorus} {A : TransverseVecLInf ι} {C : ℝ}
    (hA : ∀ᵐ x ∂transverseMeasure, ‖A x‖ ≤ S.indicator (fun _ ↦ C) x)
    (g : TransverseScalarL2) :
    ∀ᵐ x ∂transverseMeasure, x ∉ S →
      (vectorScalarMulTransverseVec ι A g :
        TransverseTorus → EuclideanSpace ℂ ι) x = 0 := by
  have hcoe : (vectorScalarMulTransverseVec ι A g :
      TransverseTorus → EuclideanSpace ℂ ι) =ᵐ[transverseMeasure]
      fun x ↦ (g : TransverseTorus → ℂ) x •
        (A : TransverseTorus → EuclideanSpace ℂ ι) x :=
    vectorScalarMulL2_coe_ae transverseMeasure A g
  filter_upwards [hA, hcoe] with x hx hcx hxS
  rw [hcx, Set.indicator_of_notMem hxS] at *
  have h0 : A x = 0 := norm_le_zero_iff.mp hx
  rw [h0, smul_zero]

end Coercivity

/-- The transverse transport term of `A_{ε,K}` is the operator `transverseCoefficientTransport`
with the coefficients `u_⊥`. -/
theorem horizontalInductionTransport_eq_transverseCoefficientTransport
    (u : TransverseRealW1Inf) (h : TransverseC2H2) :
    horizontalInductionTransport u h =
      transverseCoefficientTransport
        (fun j ↦ transverseW1InfComplexValueCoordLInf j.castSucc u) h := by
  rw [horizontalInductionTransport_apply]
  rfl

/-! ### The four terms of `eq:background-testing` -/

/-- **`I₁ = ε Re⟨∇_⊥h, ∇_⊥((1 + iβ)h)⟩`** of `eq:background-testing`. -/
def backgroundTestingDiffusion (β : TransverseScalarW1Inf) (ε : ℝ) (h : TransverseC2H2) : ℝ :=
  ε * (∑ j : Fin 2, inner ℂ (weightedTransverseStateDeriv β h j)
    (transverseVecDerivFromH2 (Fin 2) j h)).re

/-- **`I₂ = ∫ [Re ζ + ε(2πK)² + β(Im ζ + τ(s - 1))]|h|²`** of `eq:background-testing`, with
`ζ = z + iτ`. -/
def backgroundTestingPhase (β : TransverseScalarW1Inf) (ε : ℝ) (K : ℤ) (z : ℂ) (τ : ℝ)
    (s : TransverseTorus → ℝ) (h : TransverseC2H2) : ℝ :=
  ∫ x, (z.re + ε * (2 * Real.pi * (K : ℝ)) ^ 2 +
      (β.value x).re * (z.im + τ + τ * (s x - 1))) * ‖transverseH2Embedding h x‖ ^ 2
    ∂transverseMeasure

/-- **`I₃ = Re⟨u_⊥·∇_⊥h, iβh⟩`** of `eq:background-testing`. -/
def backgroundTestingTransport (β : TransverseScalarW1Inf) (u : TransverseRealW1Inf)
    (h : TransverseC2H2) : ℝ :=
  (inner ℂ (Complex.I • scalarVectorMulTransverseVec (Fin 2) β.value (transverseH2Embedding h))
    (horizontalInductionTransport u h)).re

/-- **`I₄ = -Re⟨(h·∇_⊥)u_⊥, (1 + iβ)h⟩ + 2πK ∫ β b |h|²`** of `eq:background-testing`, where `b`
is the local axial velocity `Σ_{m≠n}(u_m^loc)_3`. -/
def backgroundTestingLocal (β : TransverseScalarW1Inf) (u : TransverseRealW1Inf) (K : ℤ)
    (b : TransverseScalarLInf) (h : TransverseC2H2) : ℝ :=
  -(inner ℂ (weightedTransverseState β h) (horizontalInductionStretching u h)).re +
    2 * Real.pi * (K : ℝ) *
      ∫ x, (β.value x).re * (b x).re * ‖transverseH2Embedding h x‖ ^ 2 ∂transverseMeasure

/-- The integrand of the axial multiplier tested against `β` is integrable. -/
private theorem integrable_re_value_mul (β : TransverseScalarW1Inf) (a : TransverseScalarLInf)
    (f : TransverseC2L2) :
    Integrable (fun x ↦ (β.value x).re * (a x).re * ‖f x‖ ^ 2) transverseMeasure := by
  refine (integrable_re_scalarVectorMulTransverseVec_pair β.value a f).congr ?_
  filter_upwards [β.re_conj_value_mul a] with x hx
  rw [hx]

/-- `Re⟨βf, af⟩ = ∫ (Re β)(Re a)|f|²` for real `β`. -/
private theorem re_inner_value_mul_eq_integral (β : TransverseScalarW1Inf)
    (a : TransverseScalarLInf) (f : TransverseC2L2) :
    (inner ℂ (scalarVectorMulTransverseVec (Fin 2) β.value f)
        (scalarVectorMulTransverseVec (Fin 2) a f)).re =
      ∫ x, (β.value x).re * (a x).re * ‖f x‖ ^ 2 ∂transverseMeasure := by
  rw [re_inner_scalarVectorMulTransverseVec_pair_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [β.re_conj_value_mul a] with x hx
  rw [hx]

/-- The zeroth-order and axial terms of the pencil, tested against `(1 + iβ)h`, give `I₂` and the
local axial part of `I₄`. -/
private theorem backgroundTestingPhase_eq
    (β : TransverseScalarW1Inf) (ε : ℝ) (K : ℤ) (z : ℂ) {τ : ℝ} {s : TransverseTorus → ℝ}
    {a b : TransverseScalarLInf}
    (hsplit : ∀ᵐ x ∂transverseMeasure,
      2 * Real.pi * (K : ℝ) * (a x).re = τ * s x + 2 * Real.pi * (K : ℝ) * (b x).re)
    (h : TransverseC2H2) :
    backgroundTestingPhase β ε K z τ s h =
      (z.re + ε * (2 * Real.pi * (K : ℝ)) ^ 2) * ‖transverseH2Embedding h‖ ^ 2 +
        z.im * ∫ x, (β.value x).re * ‖transverseH2Embedding h x‖ ^ 2 ∂transverseMeasure +
        2 * Real.pi * (K : ℝ) *
          (∫ x, (β.value x).re * (a x).re * ‖transverseH2Embedding h x‖ ^ 2 ∂transverseMeasure) -
        2 * Real.pi * (K : ℝ) *
          ∫ x, (β.value x).re * (b x).re * ‖transverseH2Embedding h x‖ ^ 2 ∂transverseMeasure := by
  have h0 := (integrable_sq_norm_transverseVecL2 (transverseH2Embedding h)).const_mul
    (z.re + ε * (2 * Real.pi * (K : ℝ)) ^ 2)
  have h1 := (integrable_re_scalarVectorMulTransverseVec β.value
    (transverseH2Embedding h)).const_mul z.im
  have h2 := (integrable_re_value_mul β a (transverseH2Embedding h)).const_mul
    (2 * Real.pi * (K : ℝ))
  have h3 := (integrable_re_value_mul β b (transverseH2Embedding h)).const_mul
    (2 * Real.pi * (K : ℝ))
  rw [sq_norm_transverseVecL2_eq_integral, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul, ← integral_const_mul, ← integral_add h0 h1]
  have hadd := integral_add (h0.add h1) h2
  have hsub := integral_sub ((h0.add h1).add h2) h3
  simp only [Pi.add_apply] at hadd hsub
  rw [← hadd, ← hsub]
  refine integral_congr_ae ?_
  filter_upwards [hsplit] with x hx
  linear_combination (-(β.value x).re * ‖transverseH2Embedding h x‖ ^ 2) * hx

/-- **`eq:background-testing`**: for a divergence-free background velocity,
`Re⟨(z - A^bg)h, (1 + iβ)h⟩ = I₁ + I₂ + I₃ + I₄`.  The hypothesis splits the axial velocity into
the added axial velocity, `2πK (u^ax)_3 = τs`, and the local axial velocity `b`. -/
theorem re_inner_weightedTransverseState_horizontalInductionPencil_eq
    (β : TransverseScalarW1Inf) (u : TransverseRealW1Inf) (hu : IsTransverseDivergenceFree u)
    (ε : ℝ) (K : ℤ) (z : ℂ) {τ : ℝ} {s : TransverseTorus → ℝ} {b : TransverseScalarLInf}
    (hsplit : ∀ᵐ x ∂transverseMeasure,
      2 * Real.pi * (K : ℝ) * ((transverseW1InfComplexValueCoordLInf 2 u) x).re =
        τ * s x + 2 * Real.pi * (K : ℝ) * (b x).re)
    (h : TransverseC2H2) :
    (inner ℂ (weightedTransverseState β h)
        ((horizontalInductionOperator u ε K).pencil z h)).re =
      backgroundTestingDiffusion β ε h + backgroundTestingPhase β ε K z τ s h +
        backgroundTestingTransport β u h + backgroundTestingLocal β u K b h := by
  have hzeroth := re_inner_weightedTransverseState_smul β h
    (z + ((ε * (2 * Real.pi * (K : ℝ)) ^ 2 : ℝ) : ℂ))
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    add_zero] at hzeroth
  rw [re_inner_scalarVectorMulTransverseVec_self_eq_integral] at hzeroth
  have haxial := re_inner_weightedTransverseState_axialMultiplier β
    (transverseW1InfComplexValueCoordLInf_isReal u 2) (2 * Real.pi * (K : ℝ)) h
  rw [re_inner_value_mul_eq_integral] at haxial
  have hdiffusion : (inner ℂ (weightedTransverseState β h)
      ((ε : ℂ) • (-transverseVecLaplacianFromH2 (Fin 2) h))).re =
        backgroundTestingDiffusion β ε h := by
    rw [inner_smul_right, inner_weightedTransverseState_neg_laplacian_eq, Complex.re_ofReal_mul,
      backgroundTestingDiffusion]
  have htransport : (inner ℂ (weightedTransverseState β h)
      (horizontalInductionTransport u h)).re = backgroundTestingTransport β u h := by
    rw [weightedTransverseState, inner_add_left, Complex.add_re,
      re_inner_horizontalInductionTransport_eq_zero u hu h, zero_add, backgroundTestingTransport]
  rw [horizontalInductionPencil_apply_eq]
  simp only [inner_sub_right, inner_add_right, Complex.sub_re, Complex.add_re]
  rw [hzeroth, haxial, hdiffusion, htransport, backgroundTestingPhase_eq β ε K z hsplit h,
    backgroundTestingLocal]
  ring

/-! ### The estimates of the four terms -/

/-- **The estimate of `I₁`**: `I₁ ≥ (3ε/4)‖∇_⊥h‖₂² - ε‖∇_⊥β‖_∞²‖h‖₂²`. -/
theorem backgroundTestingDiffusion_ge (β : TransverseScalarW1Inf) {ε : ℝ} (hε : 0 ≤ ε)
    (h : TransverseC2H2) :
    3 * ε / 4 * transverseGradientEnergy h -
        ε * β.gradSupNormSq * ‖transverseH2Embedding h‖ ^ 2 ≤
      backgroundTestingDiffusion β ε h := by
  have hlap := re_inner_weightedTransverseState_neg_laplacian_ge_young β h
  rw [inner_weightedTransverseState_neg_laplacian_eq] at hlap
  have hmul := mul_le_mul_of_nonneg_left hlap hε
  rw [backgroundTestingDiffusion]
  linarith

/-- **The estimate of `I₂`**: the phase bound `eq:background-phase-positive`,
`β(Im ζ + τ(s - 1)) ≥ c₁ 1_S - c₂`, gives
`I₂ ≥ (Re ζ + ε(2πK)² - c₂)‖h‖₂² + c₁ ∫_S |h|²`. -/
theorem backgroundTestingPhase_ge
    (β : TransverseScalarW1Inf) (ε : ℝ) (K : ℤ) (z : ℂ) {τ : ℝ} {s : TransverseTorus → ℝ}
    {a b : TransverseScalarLInf}
    (hsplit : ∀ᵐ x ∂transverseMeasure,
      2 * Real.pi * (K : ℝ) * (a x).re = τ * s x + 2 * Real.pi * (K : ℝ) * (b x).re)
    {S : Set TransverseTorus} (hS : MeasurableSet S) {c₁ c₂ : ℝ}
    (hphase : ∀ᵐ x ∂transverseMeasure,
      S.indicator (fun _ ↦ c₁) x - c₂ ≤ (β.value x).re * (z.im + τ + τ * (s x - 1)))
    (h : TransverseC2H2) :
    (z.re + ε * (2 * Real.pi * (K : ℝ)) ^ 2 - c₂) * ‖transverseH2Embedding h‖ ^ 2 +
        c₁ * transverseLocalizedNorm S hS (transverseH2Embedding h) ^ 2 ≤
      backgroundTestingPhase β ε K z τ s h := by
  have hsq := integrable_sq_norm_transverseVecL2 (transverseH2Embedding h)
  have h0 := hsq.const_mul (z.re + ε * (2 * Real.pi * (K : ℝ)) ^ 2)
  have h1 := (integrable_re_scalarVectorMulTransverseVec β.value
    (transverseH2Embedding h)).const_mul z.im
  have h2 := (integrable_re_value_mul β a (transverseH2Embedding h)).const_mul
    (2 * Real.pi * (K : ℝ))
  have h3 := (integrable_re_value_mul β b (transverseH2Embedding h)).const_mul
    (2 * Real.pi * (K : ℝ))
  have hint : Integrable (fun x ↦ (z.re + ε * (2 * Real.pi * (K : ℝ)) ^ 2 +
      (β.value x).re * (z.im + τ + τ * (s x - 1))) * ‖transverseH2Embedding h x‖ ^ 2)
        transverseMeasure := by
    refine (((h0.add h1).add h2).sub h3).congr ?_
    filter_upwards [hsplit] with x hx
    simp only [Pi.add_apply, Pi.sub_apply]
    linear_combination ((β.value x).re * ‖transverseH2Embedding h x‖ ^ 2) * hx
  have hlow := hsq.const_mul (z.re + ε * (2 * Real.pi * (K : ℝ)) ^ 2 - c₂)
  have hloc := (hsq.const_mul c₁).indicator hS
  rw [sq_norm_transverseVecL2_eq_integral, transverseLocalizedNorm_sq, ← integral_const_mul,
    ← integral_const_mul, ← integral_indicator hS, ← integral_add hlow hloc,
    backgroundTestingPhase]
  refine integral_mono_ae (hlow.add hloc) hint ?_
  filter_upwards [hphase] with x hx
  have hmul := mul_le_mul_of_nonneg_right hx (sq_nonneg ‖transverseH2Embedding h x‖)
  by_cases hxS : x ∈ S
  · simp only [Set.indicator_of_mem hxS] at hmul ⊢
    linarith
  · simp only [Set.indicator_of_notMem hxS] at hmul ⊢
    linarith

/-- Pointwise Young inequality for the transport term: if `|w_j||β| ≤ C√ε` then
`|⟨iβv, Σ_j w_j d_j⟩| ≤ (ε/4)Σ_j|d_j|² + 2C²|v|²`. -/
private theorem transport_integrand_le {ε C : ℝ} (hε : 0 ≤ ε) (c : ℂ) (w : Fin 2 → ℂ)
    (hw : ∀ j, ‖w j‖ * ‖c‖ ≤ C * Real.sqrt ε) (v : C2) (d : Fin 2 → C2) :
    |(inner ℂ (Complex.I • c • v) (∑ j : Fin 2, w j • d j) : ℂ).re| ≤
      ε / 4 * (∑ j : Fin 2, ‖d j‖ ^ 2) + 2 * C ^ 2 * ‖v‖ ^ 2 := by
  have hterm : ∀ j : Fin 2, ‖c‖ * ‖v‖ * (‖w j‖ * ‖d j‖) ≤
      ε / 8 * (2 * ‖d j‖ ^ 2) + C ^ 2 * ‖v‖ ^ 2 := fun j ↦ by
    have h1 : ‖c‖ * ‖v‖ * (‖w j‖ * ‖d j‖) ≤ C * Real.sqrt ε * (‖v‖ * ‖d j‖) := by
      calc ‖c‖ * ‖v‖ * (‖w j‖ * ‖d j‖) = ‖w j‖ * ‖c‖ * (‖v‖ * ‖d j‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hw j) (by positivity)
    have h2 := Real.sq_sqrt hε
    nlinarith [sq_nonneg (Real.sqrt ε * ‖d j‖ / 2 - C * ‖v‖)]
  have hnorm : ‖∑ j : Fin 2, w j • d j‖ ≤ ∑ j : Fin 2, ‖w j‖ * ‖d j‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_smul _ _)
  calc |(inner ℂ (Complex.I • c • v) (∑ j : Fin 2, w j • d j) : ℂ).re|
      ≤ ‖Complex.I • c • v‖ * ‖∑ j : Fin 2, w j • d j‖ :=
        (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ ‖c‖ * ‖v‖ * ∑ j : Fin 2, ‖w j‖ * ‖d j‖ := by
        rw [norm_smul, norm_smul, Complex.norm_I, one_mul]
        exact mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ ≤ _ := by
        rw [Fin.sum_univ_two, Fin.sum_univ_two, mul_add]
        linarith [hterm 0, hterm 1]

/-- **The estimate of `I₃`**: with `|β w_j| ≤ C_w √ε 1_S`,
`|I₃| ≤ ∫ |β u_⊥||h||∇_⊥h| ≤ (ε/4)‖∇_⊥h‖₂² + 2C_w² ∫_S |h|²`, by Young's inequality under the
integral. -/
theorem abs_backgroundTestingTransport_le
    (β : TransverseScalarW1Inf) (u : TransverseRealW1Inf) {ε : ℝ} (hε : 0 ≤ ε)
    {S : Set TransverseTorus} (hS : MeasurableSet S) {Cw : ℝ}
    (hw : ∀ j : Fin 2, ∀ᵐ x ∂transverseMeasure,
      ‖(transverseW1InfComplexValueCoordLInf j.castSucc u) x‖ * ‖β.value x‖ ≤
        S.indicator (fun _ ↦ Cw * Real.sqrt ε) x)
    (h : TransverseC2H2) :
    |backgroundTestingTransport β u h| ≤
      ε / 4 * transverseGradientEnergy h +
        2 * Cw ^ 2 * transverseLocalizedNorm S hS (transverseH2Embedding h) ^ 2 := by
  have hsq := integrable_sq_norm_transverseVecL2 (transverseH2Embedding h)
  have hgrad := (integrable_sq_transverseGradientLength h).const_mul (ε / 4)
  have hloc := (hsq.const_mul (2 * Cw ^ 2)).indicator hS
  rw [backgroundTestingTransport, re_inner_transverseVecL2_eq_integral,
    transverseGradientEnergy_eq_integral, transverseLocalizedNorm_sq, ← integral_const_mul,
    ← integral_const_mul, ← integral_indicator hS, ← integral_add hgrad hloc,
    horizontalInductionTransport_eq_transverseCoefficientTransport]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae
    (integrable_re_inner_transverseVecL2 _ _).abs (hgrad.add hloc) ?_)
  filter_upwards [hw 0, hw 1,
    Lp.coeFn_smul Complex.I
      (scalarVectorMulTransverseVec (Fin 2) β.value (transverseH2Embedding h)),
    scalarVectorMulTransverseVec_coe_ae β.value (transverseH2Embedding h),
    Lp.coeFn_add
      (scalarVectorMulTransverseVec (Fin 2)
        (transverseW1InfComplexValueCoordLInf (Fin.castSucc 0) u)
        (transverseVecDerivFromH2 (Fin 2) 0 h))
      (scalarVectorMulTransverseVec (Fin 2)
        (transverseW1InfComplexValueCoordLInf (Fin.castSucc 1) u)
        (transverseVecDerivFromH2 (Fin 2) 1 h)),
    scalarVectorMulTransverseVec_coe_ae
      (transverseW1InfComplexValueCoordLInf (Fin.castSucc 0) u)
      (transverseVecDerivFromH2 (Fin 2) 0 h),
    scalarVectorMulTransverseVec_coe_ae
      (transverseW1InfComplexValueCoordLInf (Fin.castSucc 1) u)
      (transverseVecDerivFromH2 (Fin 2) 1 h)] with x hw0 hw1 hsmul hβ hadd h0 h1
  have hcoef : transverseCoefficientTransport
      (fun j ↦ transverseW1InfComplexValueCoordLInf j.castSucc u) h x =
        ∑ j : Fin 2, (transverseW1InfComplexValueCoordLInf j.castSucc u) x •
          transverseVecDerivFromH2 (Fin 2) j h x := by
    rw [Fin.sum_univ_two, ← h0, ← h1, transverseCoefficientTransport, Fin.sum_univ_two]
    exact hadd
  have hlength : transverseGradientLength h x ^ 2 =
      ∑ j : Fin 2, ‖transverseVecDerivFromH2 (Fin 2) j h x‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hpair : (inner ℂ ((Complex.I • scalarVectorMulTransverseVec (Fin 2) β.value
      (transverseH2Embedding h) : TransverseC2L2) x)
        (transverseCoefficientTransport
          (fun j ↦ transverseW1InfComplexValueCoordLInf j.castSucc u) h x) : ℂ) =
      inner ℂ (Complex.I • β.value x • transverseH2Embedding h x)
        (∑ j : Fin 2, (transverseW1InfComplexValueCoordLInf j.castSucc u) x •
          transverseVecDerivFromH2 (Fin 2) j h x) := by
    rw [hcoef, hsmul, Pi.smul_apply, hβ]
  rw [hpair, hlength]
  by_cases hxS : x ∈ S
  · rw [Set.indicator_of_mem hxS] at hw0 hw1 ⊢
    exact transport_integrand_le hε _ _ (Fin.forall_fin_two.2 ⟨hw0, hw1⟩) _ _
  · rw [Set.indicator_of_notMem hxS] at hw0 hw1 ⊢
    have hzero := transport_integrand_le (C := 0) hε (β.value x)
      (fun j ↦ (transverseW1InfComplexValueCoordLInf j.castSucc u) x)
      (Fin.forall_fin_two.2 ⟨by simpa using hw0, by simpa using hw1⟩)
      (transverseH2Embedding h x) (fun j ↦ transverseVecDerivFromH2 (Fin 2) j h x)
    simpa using hzero

/-- Pure scalar form of the stretching absorption
(the stretching part of `I₄` in the proof of `prop:background-resolvent`): a pairing bounded
by `M b` with `M ≤ 2m` and `b ≤ C m` is bounded by `2C m²`. -/
private theorem stretching_absorption {a b m M C : ℝ} (h1 : a ≤ M * b)
    (h2 : b ≤ C * m) (h3 : M ≤ 2 * m) (hb : 0 ≤ b) (hm : 0 ≤ m) :
    a ≤ 2 * C * m ^ 2 := by
  calc a ≤ M * b := h1
    _ ≤ 2 * m * (C * m) := mul_le_mul h3 h2 hb (by linarith)
    _ = 2 * C * m ^ 2 := by ring

/-- **The estimate of `I₄`**: with `|(∂_j u)_⊥| ≤ C_s 1_S` and `|2πK β b| ≤ C_a 1_S`,
`|I₄| ≤ (4C_s + C_a) ∫_S |h|²`. -/
theorem abs_backgroundTestingLocal_le
    (β : TransverseScalarW1Inf) (hβ : ‖β.value‖ ≤ 1) (u : TransverseRealW1Inf) (K : ℤ)
    {b : TransverseScalarLInf} {S : Set TransverseTorus} (hS : MeasurableSet S)
    {Cs Ca : ℝ} (hCs : 0 ≤ Cs)
    (hgrad : ∀ j : Fin 2, ∀ᵐ x ∂transverseMeasure,
      ‖(transverseW1InfHorizontalDerivLInf j u) x‖ ≤ S.indicator (fun _ ↦ Cs) x)
    (hlocal : ∀ᵐ x ∂transverseMeasure,
      |2 * Real.pi * (K : ℝ) * ((β.value x).re * (b x).re)| ≤ S.indicator (fun _ ↦ Ca) x)
    (h : TransverseC2H2) :
    |backgroundTestingLocal β u K b h| ≤
      (4 * Cs + Ca) * transverseLocalizedNorm S hS (transverseH2Embedding h) ^ 2 := by
  have hstretch : ∀ j : Fin 2,
      |(inner ℂ (weightedTransverseState β h)
        (vectorScalarMulTransverseC2 (transverseW1InfHorizontalDerivLInf j u)
          (transverseCoordL2 j (transverseH2Embedding h)))).re| ≤
        2 * Cs * transverseLocalizedNorm S hS (transverseH2Embedding h) ^ 2 := fun j ↦
    stretching_absorption
      (abs_re_inner_le_localized hS (weightedTransverseState β h)
        (vectorScalarMulTransverseVec_ae_zero_off (hgrad j)
          (transverseCoordL2 j (transverseH2Embedding h))))
      (norm_vectorScalarMulTransverseVec_coord_le_of_ae_indicator hS hCs (hgrad j) j
        (transverseH2Embedding h))
      (transverseLocalizedNorm_weightedTransverseState_le hS β hβ h) (norm_nonneg _)
      (transverseLocalizedNorm_nonneg S hS (transverseH2Embedding h))
  have hstretching : |(inner ℂ (weightedTransverseState β h)
      (horizontalInductionStretching u h)).re| ≤
        4 * Cs * transverseLocalizedNorm S hS (transverseH2Embedding h) ^ 2 := by
    rw [horizontalInductionStretching_apply, Fin.sum_univ_two, inner_add_right, Complex.add_re]
    refine (abs_add_le _ _).trans ?_
    linarith [hstretch 0, hstretch 1]
  have hsq := integrable_sq_norm_transverseVecL2 (transverseH2Embedding h)
  have haxial : |2 * Real.pi * (K : ℝ) *
      ∫ x, (β.value x).re * (b x).re * ‖transverseH2Embedding h x‖ ^ 2 ∂transverseMeasure| ≤
        Ca * transverseLocalizedNorm S hS (transverseH2Embedding h) ^ 2 := by
    have hint := (integrable_re_value_mul β b (transverseH2Embedding h)).const_mul
      (2 * Real.pi * (K : ℝ))
    rw [transverseLocalizedNorm_sq, ← integral_const_mul, ← integral_const_mul,
      ← integral_indicator hS]
    refine abs_integral_le_integral_abs.trans
      (integral_mono_ae hint.abs ((hsq.const_mul Ca).indicator hS) ?_)
    filter_upwards [hlocal] with x hx
    have hmul := mul_le_mul_of_nonneg_right hx (sq_nonneg ‖transverseH2Embedding h x‖)
    have habs : |2 * Real.pi * (K : ℝ) *
        ((β.value x).re * (b x).re * ‖transverseH2Embedding h x‖ ^ 2)| =
          |2 * Real.pi * (K : ℝ) * ((β.value x).re * (b x).re)| *
            ‖transverseH2Embedding h x‖ ^ 2 := by
      rw [← abs_of_nonneg (sq_nonneg ‖transverseH2Embedding h x‖), ← abs_mul, abs_sq]
      ring_nf
    rw [habs]
    refine hmul.trans_eq ?_
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS, Set.indicator_of_mem hxS]
    · rw [Set.indicator_of_notMem hxS, Set.indicator_of_notMem hxS, zero_mul]
  rw [backgroundTestingLocal]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  linarith

/--
**`eq:background-coercivity`** on two components.

For a real periodic `W^{1,∞}` velocity `u` with vanishing transverse weak divergence, a scalar
multiplier `β` with `|β| ≤ 1`, a splitting `2πK u_3 = τs + 2πK b` of the axial velocity, and a
measurable set `S` (the union `𝒞_n` of the supports of the nonselected cells) carrying the
coefficient estimates

* `hphase`  — `eq:background-phase-positive`: `β(Im ζ + τ(s - 1)) ≥ c₁ 1_S - c₂`, `ζ = z + iτ`,
* `hw`      — `|w_j| |β| ≤ C_w √ε 1_S`,
* `hgrad`   — `|(∂_j u)_⊥| ≤ C_s 1_S`,
* `hlocal`  — `|2πK β b| ≤ C_a 1_S`  (the last three are `eq:background-local-coefficients`),

the weighted test field `(1 + iβ)h` satisfies

`Re⟨(z - A)h, (1+iβ)h⟩ ≥ (ε/2)‖∇_⊥h‖² + (Re z + ε(2πK)² - c₂ - ε‖∇β‖_∞²)‖h‖²`
`  + (c₁ - (2C_w² + 4C_s + C_a)) ∫_S|h|²`.

In the paper `c₁ = τ c_q²/2`, `c₂ = M²/(2τ)`, `C₀ = 2C_w² + 4C_s + C_a` and
`C₁ δ₊ d(K₀)² ≥ ε‖∇β‖_∞²`; `C₀` does not depend on `τ`.
-/
theorem re_inner_weightedTransverseState_horizontalInductionPencil_ge
    (β : TransverseScalarW1Inf) (hβ : ‖β.value‖ ≤ 1)
    (u : TransverseRealW1Inf) (hu : IsTransverseDivergenceFree u)
    {ε : ℝ} (hε : 0 < ε) (K : ℤ) (z : ℂ)
    {τ : ℝ} {s : TransverseTorus → ℝ} {b : TransverseScalarLInf}
    (hsplit : ∀ᵐ x ∂transverseMeasure,
      2 * Real.pi * (K : ℝ) * ((transverseW1InfComplexValueCoordLInf 2 u) x).re =
        τ * s x + 2 * Real.pi * (K : ℝ) * (b x).re)
    {S : Set TransverseTorus} (hS : MeasurableSet S)
    {c₁ c₂ Cw Cs Ca : ℝ} (hCs : 0 ≤ Cs)
    (hphase : ∀ᵐ x ∂transverseMeasure,
      S.indicator (fun _ ↦ c₁) x - c₂ ≤ (β.value x).re * (z.im + τ + τ * (s x - 1)))
    (hw : ∀ j : Fin 2, ∀ᵐ x ∂transverseMeasure,
      ‖(transverseW1InfComplexValueCoordLInf j.castSucc u) x‖ * ‖β.value x‖ ≤
        S.indicator (fun _ ↦ Cw * Real.sqrt ε) x)
    (hgrad : ∀ j : Fin 2, ∀ᵐ x ∂transverseMeasure,
      ‖(transverseW1InfHorizontalDerivLInf j u) x‖ ≤ S.indicator (fun _ ↦ Cs) x)
    (hlocal : ∀ᵐ x ∂transverseMeasure,
      |2 * Real.pi * (K : ℝ) * ((β.value x).re * (b x).re)| ≤ S.indicator (fun _ ↦ Ca) x)
    (h : TransverseC2H2) :
    ε / 2 * transverseGradientEnergy h +
          (z.re + ε * (2 * Real.pi * (K : ℝ)) ^ 2 - c₂ - ε * β.gradSupNormSq) *
            ‖transverseH2Embedding h‖ ^ 2 +
          (c₁ - (2 * Cw ^ 2 + 4 * Cs + Ca)) *
            transverseLocalizedNorm S hS (transverseH2Embedding h) ^ 2 ≤
      (inner ℂ (weightedTransverseState β h)
        ((horizontalInductionOperator u ε K).pencil z h)).re := by
  rw [re_inner_weightedTransverseState_horizontalInductionPencil_eq β u hu ε K z hsplit h]
  have h1 := backgroundTestingDiffusion_ge β hε.le h
  have h2 := backgroundTestingPhase_ge β ε K z hsplit hS hphase h
  have h3 := (abs_le.mp (abs_backgroundTestingTransport_le β u hε.le hS hw h)).1
  have h4 := (abs_le.mp
    (abs_backgroundTestingLocal_le β hβ u K hS hCs hgrad hlocal h)).1
  linarith

/-! ## Injectivity and the a-priori bound `eq:bg-resolvent` -/

/--
The hypotheses of `eq:background-coercivity` at one
spectral parameter, bundled.  `growth` is the paper's `g_* - M²/(2τ) - C₁δ₊d(K₀)²`
after the choices `eq:axial-separation-choice` and `eq:background-diffusion-small`;
`core_nonneg` is `τ c_q²/2 ≥ C₀`, implied by the second half `τ c_q²/2 ≥ C₀ + 1` of
`eq:axial-separation-choice`.

`Global/GlobalParameterChoice.lean` assembles the parameter chain `q → τ → K₀` that produces
such a datum uniformly in `n`, `δ ∈ I` and `z ∈ 𝒢_τ`; this module only has to exhibit the
fields.
-/
structure BackgroundCoercivity (β : TransverseScalarW1Inf) (u : TransverseRealW1Inf)
    (ε : ℝ) (K : ℤ) (z : ℂ) (S : Set TransverseTorus) where
  /-- The union of the nonselected cores is measurable. -/
  measurable : MeasurableSet S
  /-- The diffusivity is positive. -/
  eps_pos : 0 < ε
  /-- `|β_n| ≤ 1` (`eq:background-multiplier-bounds`). -/
  norm_value_le_one : ‖β.value‖ ≤ 1
  /-- `Div_⊥ u^bg = 0` (used before `eq:background-testing`). -/
  divergenceFree : IsTransverseDivergenceFree u
  /-- The axial shift `τ`; the paper's `ζ` is `z + iτ`. -/
  shift : ℝ
  /-- The function `s_n` of `eq:background-multiplier`. -/
  ratioSum : TransverseTorus → ℝ
  /-- The local axial velocity `Σ_{m≠n}(u_m^loc)_3`. -/
  localAxial : TransverseScalarLInf
  /-- `2πK_n (u^bg)_3 = τ s_n + 2πK_n Σ_{m≠n}(u_m^loc)_3`. -/
  axial_split : ∀ᵐ x ∂transverseMeasure,
    2 * Real.pi * (K : ℝ) * ((transverseW1InfComplexValueCoordLInf 2 u) x).re =
      shift * ratioSum x + 2 * Real.pi * (K : ℝ) * (localAxial x).re
  /-- `τ c_q²/2`, the localised gain of `eq:background-phase-positive`. -/
  phaseFloor : ℝ
  /-- `M²/(2τ)`, the global loss of `eq:background-phase-positive`. -/
  phaseDefect : ℝ
  /-- `C_w` of `|β_n w| ≤ C_w √ε 1_S` (`eq:background-local-coefficients`). -/
  transportConstant : ℝ
  /-- `C_s` of `|∇_⊥ w| ≤ C_s 1_S` (`eq:background-local-coefficients`). -/
  stretchingConstant : ℝ
  /-- `C_a` of `|2πK_n β_n Σ_{m≠n}(u_m^loc)_3| ≤ C_a 1_S` (`eq:background-local-coefficients`). -/
  localAxialConstant : ℝ
  /-- The transport constant is nonnegative. -/
  transportConstant_nonneg : 0 ≤ transportConstant
  /-- The stretching constant is nonnegative. -/
  stretchingConstant_nonneg : 0 ≤ stretchingConstant
  /-- The pointwise phase bound `eq:background-phase-positive`. -/
  phase : ∀ᵐ x ∂transverseMeasure,
    S.indicator (fun _ ↦ phaseFloor) x - phaseDefect ≤
      (β.value x).re * (z.im + shift + shift * (ratioSum x - 1))
  /-- The transport coefficient bound of `eq:background-local-coefficients`. -/
  transport : ∀ j : Fin 2, ∀ᵐ x ∂transverseMeasure,
    ‖(transverseW1InfComplexValueCoordLInf j.castSucc u) x‖ * ‖β.value x‖ ≤
      S.indicator (fun _ ↦ transportConstant * Real.sqrt ε) x
  /-- The stretching coefficient bound of `eq:background-local-coefficients`. -/
  stretching : ∀ j : Fin 2, ∀ᵐ x ∂transverseMeasure,
    ‖(transverseW1InfHorizontalDerivLInf j u) x‖ ≤
      S.indicator (fun _ ↦ stretchingConstant) x
  /-- The local axial bound of `eq:background-local-coefficients`. -/
  localAxial_le : ∀ᵐ x ∂transverseMeasure,
    |2 * Real.pi * (K : ℝ) * ((β.value x).re * (localAxial x).re)| ≤
      S.indicator (fun _ ↦ localAxialConstant) x
  /-- `τ c_q²/2 ≥ C₀`, implied by the second half of `eq:axial-separation-choice`. -/
  core_nonneg :
    2 * transportConstant ^ 2 + 4 * stretchingConstant + localAxialConstant ≤ phaseFloor
  /-- The retained growth rate `g_* - M²/(2τ) - C₁δ₊d(K₀)²`. -/
  growth : ℝ
  /-- The retained growth rate is positive (`eq:axial-separation-choice`,
  `eq:background-diffusion-small`). -/
  growth_pos : 0 < growth
  /-- The retained growth rate is dominated by the coercivity coefficient. -/
  growth_le :
    growth ≤ z.re + ε * (2 * Real.pi * (K : ℝ)) ^ 2 - phaseDefect -
      ε * β.gradSupNormSq

namespace BackgroundCoercivity

variable {β : TransverseScalarW1Inf} {u : TransverseRealW1Inf} {ε : ℝ} {K : ℤ}
  {z : ℂ} {S : Set TransverseTorus}

/-- `eq:background-coercivity` with the localised term discarded:
`Re 𝔞_z(h,(1+iβ)h) ≥ (ε/2)‖∇_⊥h‖² + g‖h‖²`. -/
theorem re_inner_pencil_ge (D : BackgroundCoercivity β u ε K z S)
    (h : TransverseC2H2) :
    ε / 2 * transverseGradientEnergy h +
        D.growth * ‖transverseH2Embedding h‖ ^ 2 ≤
      (inner ℂ (weightedTransverseState β h)
        ((horizontalInductionOperator u ε K).pencil z h)).re := by
  have hmain := re_inner_weightedTransverseState_horizontalInductionPencil_ge β
    D.norm_value_le_one u D.divergenceFree D.eps_pos K z D.axial_split D.measurable
    D.stretchingConstant_nonneg D.phase D.transport D.stretching D.localAxial_le h
  have h1 : D.growth * ‖transverseH2Embedding h‖ ^ 2 ≤
      (z.re + ε * (2 * Real.pi * (K : ℝ)) ^ 2 - D.phaseDefect -
        ε * β.gradSupNormSq) * ‖transverseH2Embedding h‖ ^ 2 :=
    mul_le_mul_of_nonneg_right D.growth_le (sq_nonneg _)
  have h2 : 0 ≤ (D.phaseFloor - (2 * D.transportConstant ^ 2 + 4 * D.stretchingConstant +
      D.localAxialConstant)) *
      transverseLocalizedNorm S D.measurable (transverseH2Embedding h) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr D.core_nonneg) (sq_nonneg _)
  linarith

/-- The weighted test field costs at most `√2‖h‖₂` (the `√2` bound at the end of the proof
of `prop:background-resolvent`). -/
theorem re_inner_pencil_le (D : BackgroundCoercivity β u ε K z S)
    (h : TransverseC2H2) :
    (inner ℂ (weightedTransverseState β h)
        ((horizontalInductionOperator u ε K).pencil z h)).re ≤
      Real.sqrt 2 * ‖transverseH2Embedding h‖ *
        ‖(horizontalInductionOperator u ε K).pencil z h‖ :=
  le_trans (le_abs_self _)
    (abs_re_inner_weightedTransverseState_le β D.norm_value_le_one h _)

/-- **The `L²` half of `eq:bg-resolvent`**:
`g‖h‖₂ ≤ √2‖(z - A^bg)h‖₂`. -/
theorem growth_mul_norm_le (D : BackgroundCoercivity β u ε K z S)
    (h : TransverseC2H2) :
    D.growth * ‖transverseH2Embedding h‖ ≤
      Real.sqrt 2 * ‖(horizontalInductionOperator u ε K).pencil z h‖ := by
  have hge := D.re_inner_pencil_ge h
  have hle := D.re_inner_pencil_le h
  have hE := transverseGradientEnergy_nonneg h
  have hkey : D.growth * ‖transverseH2Embedding h‖ ^ 2 ≤
      Real.sqrt 2 * ‖transverseH2Embedding h‖ *
        ‖(horizontalInductionOperator u ε K).pencil z h‖ := by
    nlinarith [hge, hle, hE, D.eps_pos]
  rcases eq_or_lt_of_le (norm_nonneg (transverseH2Embedding h)) with hN | hN
  · rw [← hN, mul_zero]
    positivity
  · nlinarith [hkey, hN]

/-- **The gradient half of `eq:bg-resolvent`**: `g ε‖∇_⊥h‖₂² ≤ 4‖(z - A^bg)h‖₂²`. -/
theorem growth_mul_eps_gradientEnergy_le (D : BackgroundCoercivity β u ε K z S)
    (h : TransverseC2H2) :
    D.growth * (ε * transverseGradientEnergy h) ≤
      4 * ‖(horizontalInductionOperator u ε K).pencil z h‖ ^ 2 := by
  have hge := D.re_inner_pencil_ge h
  have hle := D.re_inner_pencil_le h
  have hgn := D.growth_mul_norm_le h
  have hmul : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hf := norm_nonneg ((horizontalInductionOperator u ε K).pencil z h)
  have hgN2 : 0 ≤ D.growth * ‖transverseH2Embedding h‖ ^ 2 :=
    mul_nonneg D.growth_pos.le (sq_nonneg _)
  have hE1 : ε * transverseGradientEnergy h ≤
      2 * (Real.sqrt 2 * ‖transverseH2Embedding h‖ *
        ‖(horizontalInductionOperator u ε K).pencil z h‖) := by
    linarith
  have hE2 : D.growth * (ε * transverseGradientEnergy h) ≤
      D.growth * (2 * (Real.sqrt 2 * ‖transverseH2Embedding h‖ *
        ‖(horizontalInductionOperator u ε K).pencil z h‖)) :=
    mul_le_mul_of_nonneg_left hE1 D.growth_pos.le
  have hE4 : 2 * Real.sqrt 2 *
        ‖(horizontalInductionOperator u ε K).pencil z h‖ *
          (D.growth * ‖transverseH2Embedding h‖) ≤
      2 * Real.sqrt 2 * ‖(horizontalInductionOperator u ε K).pencil z h‖ *
        (Real.sqrt 2 * ‖(horizontalInductionOperator u ε K).pencil z h‖) :=
    mul_le_mul_of_nonneg_left hgn (by positivity)
  nlinarith [hE2, hE4, hmul]

/-- The constant of `eq:bg-resolvent` in terms
of the retained growth rate `g`: `‖h‖₂ + √ε‖∇_⊥h‖₂ ≤ (√2/g + 2/√g)‖f‖₂`. -/
def backgroundResolventConstant (g : ℝ) : ℝ := Real.sqrt 2 / g + 2 / Real.sqrt g

/-- **`eq:bg-resolvent`**:
`‖h‖₂ + √ε‖∇_⊥h‖₂ ≤ C‖(z - A^bg_{ε,n})h‖₂` with the explicit constant
`C = √2/g + 2/√g`, which depends on no parameter other than the retained growth rate. -/
theorem norm_add_sqrt_eps_gradientEnergy_le
    (D : BackgroundCoercivity β u ε K z S) (h : TransverseC2H2) :
    ‖transverseH2Embedding h‖ +
        Real.sqrt (ε * transverseGradientEnergy h) ≤
      backgroundResolventConstant D.growth *
        ‖(horizontalInductionOperator u ε K).pencil z h‖ := by
  have hg := D.growth_pos
  have hf := norm_nonneg ((horizontalInductionOperator u ε K).pencil z h)
  have h1 : ‖transverseH2Embedding h‖ ≤
      Real.sqrt 2 / D.growth *
        ‖(horizontalInductionOperator u ε K).pencil z h‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hg]
    have := D.growth_mul_norm_le h
    linarith [this]
  have h2 : Real.sqrt (ε * transverseGradientEnergy h) ≤
      2 / Real.sqrt D.growth *
        ‖(horizontalInductionOperator u ε K).pencil z h‖ := by
    have hsg : 0 < Real.sqrt D.growth := Real.sqrt_pos.mpr hg
    rw [div_mul_eq_mul_div, le_div_iff₀ hsg]
    have hprod : Real.sqrt D.growth * Real.sqrt (ε * transverseGradientEnergy h) =
        Real.sqrt (D.growth * (ε * transverseGradientEnergy h)) :=
      (Real.sqrt_mul hg.le _).symm
    rw [mul_comm (Real.sqrt (ε * transverseGradientEnergy h)) (Real.sqrt D.growth),
      hprod]
    have hbound := D.growth_mul_eps_gradientEnergy_le h
    have hsq : D.growth * (ε * transverseGradientEnergy h) ≤
        (2 * ‖(horizontalInductionOperator u ε K).pencil z h‖) ^ 2 := by
      nlinarith [hbound]
    calc Real.sqrt (D.growth * (ε * transverseGradientEnergy h)) ≤
          Real.sqrt ((2 * ‖(horizontalInductionOperator u ε K).pencil z h‖) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = 2 * ‖(horizontalInductionOperator u ε K).pencil z h‖ :=
          Real.sqrt_sq (by positivity)
  rw [backgroundResolventConstant, add_mul]
  linarith

/-- Coercivity forces the kernel of the pencil to be trivial. -/
theorem eq_zero_of_pencil_eq_zero (D : BackgroundCoercivity β u ε K z S)
    {h : TransverseC2H2}
    (hh : (horizontalInductionOperator u ε K).pencil z h = 0) : h = 0 := by
  have hbound := D.growth_mul_norm_le h
  rw [hh, norm_zero, mul_zero] at hbound
  have hzero : ‖transverseH2Embedding h‖ = 0 := by
    have := norm_nonneg (transverseH2Embedding h)
    nlinarith [hbound, D.growth_pos]
  have : transverseH2Embedding h = 0 := norm_eq_zero.mp hzero
  exact transverseH2Embedding_injective (by rw [this, map_zero])

/--
**Injectivity of `z - A^bg_{ε,n}` on `𝒢_τ`**, the first of the two consequences of
`eq:background-coercivity` under the parameter choices `eq:axial-separation-choice`
and `eq:background-diffusion-small`.

Together with Fredholm index zero (`lem:torus-sector-basic`) it gives the resolvent, in
`Global/TorusBackgroundResolvent.lean`.
-/
theorem pencil_injective (D : BackgroundCoercivity β u ε K z S) :
    Function.Injective ((horizontalInductionOperator u ε K).pencil z) := by
  intro a b hab
  have h0 : (horizontalInductionOperator u ε K).pencil z (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  exact sub_eq_zero.mp (D.eq_zero_of_pencil_eq_zero h0)

end BackgroundCoercivity

end

end FastDynamo
