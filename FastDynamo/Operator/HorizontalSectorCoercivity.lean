/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Analysis.BoundedOperatorMultiplier
public import FastDynamo.Analysis.TransverseWeightedDiffusion
public import FastDynamo.Global.HorizontalTransportSkewness

/-!
# Coercivity of the horizontal pencil at large real part

The energy estimate in the proof of Paper Lemma 5.1 (`lem:torus-sector-basic`).  For a real
velocity `w ∈ W^{1,∞}(T²; ℝ³)` with `Div_⊥ w_⊥ = 0`, every `z ∈ ℂ` and every `h ∈ H²(T²; ℂ²)`,

`Re ⟨(z - A_{ε,K}[w])h, h⟩ ≥ ε‖∇_⊥h‖₂² + (Re z + ε(2πK)² - ‖∇_⊥w_⊥‖_∞)‖h‖₂²`.

The diffusion term gives the gradient energy after an integration by parts, the transport term
`w_⊥·∇_⊥h` has zero real part because `Div_⊥ w_⊥ = 0`, the axial term `2πiK w₃h` has zero real
part because `w₃` is real, and the stretching term `(h·∇_⊥)w_⊥` is bounded by
`‖∇_⊥w_⊥‖_∞‖h‖₂`.  In particular `z - A_{ε,K}[w]` is injective for `Re z > ‖∇_⊥w_⊥‖_∞`.

`‖∇_⊥w_⊥‖_∞` is the `L^∞` norm of the matrix field `horizontalVelocityGradient w`, the matrices
carrying the operator norm on `ℂ²`.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open MeasureTheory
open scoped ENNReal

/-! ## The horizontal velocity gradient -/

/-- The matrix field `∇_⊥w_⊥ : h ↦ (h·∇_⊥)w_⊥ = ∑_{j<2} h_j (∂_j w)_⊥` on `T²`. -/
def horizontalVelocityGradient (w : TransverseRealW1Inf) :
    Lp (C2 →L[ℂ] C2) ∞ transverseMeasure :=
  ∑ j : Fin 2, ((ContinuousLinearMap.smulRightL ℂ C2 C2
    (EuclideanSpace.proj j)).compLpL ∞ transverseMeasure)
      (transverseW1InfHorizontalDerivLInf j w)

/-- The stretching term is multiplication by the matrix field `∇_⊥w_⊥`. -/
theorem operatorMul_horizontalVelocityGradient
    (w : TransverseRealW1Inf) (h : TransverseC2H2) :
    operatorMulL2 transverseMeasure (horizontalVelocityGradient w) (transverseH2Embedding h) =
      horizontalInductionStretching w h := by
  rw [horizontalInductionStretching_apply]
  apply Lp.ext
  filter_upwards [operatorMulL2_coe_ae transverseMeasure (horizontalVelocityGradient w)
      (transverseH2Embedding h),
    Lp.coeFn_finsetSum Finset.univ (fun j : Fin 2 ↦
      ((ContinuousLinearMap.smulRightL ℂ C2 C2 (EuclideanSpace.proj j)).compLpL ∞
        transverseMeasure) (transverseW1InfHorizontalDerivLInf j w)),
    ae_all_iff.2 fun j : Fin 2 ↦ (ContinuousLinearMap.smulRightL ℂ C2 C2
      (EuclideanSpace.proj j)).coeFn_compLpL (transverseW1InfHorizontalDerivLInf j w),
    Lp.coeFn_finsetSum Finset.univ (fun j : Fin 2 ↦ vectorScalarMulTransverseC2
      (transverseW1InfHorizontalDerivLInf j w)
        (transverseCoordL2 j (transverseH2Embedding h))),
    ae_all_iff.2 fun j : Fin 2 ↦ vectorScalarMulL2_coe_ae transverseMeasure
      (transverseW1InfHorizontalDerivLInf j w)
        (transverseCoordL2 j (transverseH2Embedding h)),
    ae_all_iff.2 fun j : Fin 2 ↦ (EuclideanSpace.proj (𝕜 := ℂ) j).coeFn_compLpL
      (transverseH2Embedding h)] with x hmul hsum hterm hright hrightj hcoord
  rw [hmul, horizontalVelocityGradient, hsum, hright]
  simp only [Finset.sum_apply, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hterm j]
  refine Eq.trans ?_ (hrightj j).symm
  exact congrArg (fun c : ℂ ↦ c • (transverseW1InfHorizontalDerivLInf j w) x) (hcoord j).symm

/-- `‖(h·∇_⊥)w_⊥‖₂ ≤ ‖∇_⊥w_⊥‖_∞ ‖h‖₂`. -/
theorem norm_horizontalInductionStretching_le
    (w : TransverseRealW1Inf) (h : TransverseC2H2) :
    ‖horizontalInductionStretching w h‖ ≤
      ‖horizontalVelocityGradient w‖ * ‖transverseH2Embedding h‖ := by
  rw [← operatorMul_horizontalVelocityGradient]
  exact norm_operatorMulL2_apply_apply_le transverseMeasure _ _

/-! ## The energy estimate -/

/-- **Coercivity in the proof of Lemma 5.1**: if `Div_⊥ w_⊥ = 0`, then
`Re ⟨h, (z - A_{ε,K}[w])h⟩ ≥ ε‖∇_⊥h‖₂² + (Re z + ε(2πK)² - ‖∇_⊥w_⊥‖_∞)‖h‖₂²`. -/
theorem re_inner_horizontalInductionPencil_ge
    (w : TransverseRealW1Inf) (hw : IsTransverseDivergenceFree w)
    (ε : ℝ) (K : ℤ) (z : ℂ) (h : TransverseC2H2) :
    ε * transverseGradientEnergy h +
        (z.re + ε * (2 * Real.pi * (K : ℝ)) ^ 2 - ‖horizontalVelocityGradient w‖) *
          ‖transverseH2Embedding h‖ ^ 2 ≤
      (inner ℂ (transverseH2Embedding h)
        ((horizontalInductionOperator w ε K).pencil z h)).re := by
  -- diffusion
  have hlap : inner ℂ (transverseH2Embedding h) (-transverseVecLaplacianFromH2 (Fin 2) h) =
      ((transverseGradientEnergy h : ℝ) : ℂ) := by
    rw [inner_neg_right, inner_transverseLaplacianFromH2_eq_neg_sum
      (fun j ↦ transverseVecDerivFromH2_hasFourierDerivative j h) h, neg_neg,
      transverseGradientEnergy]
    push_cast
    exact Finset.sum_congr rfl fun j _ ↦ inner_self_eq_norm_sq_to_K _
  -- zeroth-order multiplier
  have hself : inner ℂ (transverseH2Embedding h) (transverseH2Embedding h) =
      ((‖transverseH2Embedding h‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  -- axial transport
  have hax := im_inner_self_scalarVectorMulTransverse_eq_zero
    (transverseW1InfComplexValueCoordLInf_isReal w 2) (transverseH2Embedding h)
  -- transport
  have htr := re_inner_horizontalInductionTransport_eq_zero w hw h
  -- stretching
  have hst : (inner ℂ (transverseH2Embedding h) (horizontalInductionStretching w h)).re ≤
      ‖horizontalVelocityGradient w‖ * ‖transverseH2Embedding h‖ ^ 2 := by
    calc (inner ℂ (transverseH2Embedding h) (horizontalInductionStretching w h)).re
        ≤ ‖transverseH2Embedding h‖ * ‖horizontalInductionStretching w h‖ :=
          (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ ‖transverseH2Embedding h‖ *
          (‖horizontalVelocityGradient w‖ * ‖transverseH2Embedding h‖) := by
          gcongr
          exact norm_horizontalInductionStretching_le w h
      _ = _ := by ring
  rw [horizontalInductionPencil_apply_eq]
  simp only [inner_sub_right, inner_add_right, inner_smul_right, hlap, hself, Complex.sub_re,
    Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, htr]
  rw [show (inner ℂ (transverseH2Embedding h) (scalarVectorMulTransverseC2
    (transverseW1InfComplexValueCoordLInf 2 w) (transverseH2Embedding h)) : ℂ).im = 0 from hax]
  linarith

/-- For `ε ≥ 0`, `Div_⊥ w_⊥ = 0` and `Re z > ‖∇_⊥w_⊥‖_∞`, the pencil `z - A_{ε,K}[w]` is
injective on `H²(T²; ℂ²)`. -/
theorem horizontalInductionPencil_injective_of_lt_re
    (w : TransverseRealW1Inf) (hw : IsTransverseDivergenceFree w)
    {ε : ℝ} (hε : 0 ≤ ε) (K : ℤ) {z : ℂ} (hz : ‖horizontalVelocityGradient w‖ < z.re) :
    Function.Injective ((horizontalInductionOperator w ε K).pencil z) := by
  rw [injective_iff_map_eq_zero]
  intro h hh
  have hmain := re_inner_horizontalInductionPencil_ge w hw ε K z h
  rw [hh, inner_zero_right, Complex.zero_re] at hmain
  have hE := mul_nonneg hε (transverseGradientEnergy_nonneg h)
  have hK := mul_nonneg hε (sq_nonneg (2 * Real.pi * (K : ℝ)))
  have hcoef : 0 < z.re + ε * (2 * Real.pi * (K : ℝ)) ^ 2 - ‖horizontalVelocityGradient w‖ := by
    linarith
  have hsq : ‖transverseH2Embedding h‖ ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < ‖transverseH2Embedding h‖ ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    nlinarith [mul_pos hcoef hpos]
  exact transverseH2Embedding_injective
    (by rw [norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsq), map_zero])

end

end FastDynamo
