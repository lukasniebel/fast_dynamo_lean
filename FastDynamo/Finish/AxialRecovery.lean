/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Analysis.TransverseVecMultipliers
public import FastDynamo.Dynamics.Assembly.AxialSectorDomain
public import FastDynamo.Finish.AxialRecoveredField
public import FastDynamo.Operator.CurlFormHMinus1

/-!
# `lem:axial-recovery`: recovery of the axial magnetic component

Let `ε > 0`, `K ∈ ℤ \ {0}`, let `u` be a divergence-free `x₃`-independent `W^{1,∞}` velocity and
let `0 ≠ h ∈ H²(T²; ℂ²)` satisfy `A_{ε,K} h = λ h` (`eq:torus-sector`).  With

`b₃ = -Div⊥h/(2πiK)`,  `b = (h, b₃)`,  `V(y, x₃) = e^{2πiKx₃} b(y)`,

`lem:axial-recovery` (Lemma 8.1) states `b ∈ H²(T²; ℂ³)`, `0 ≠ V ∈ H²(T³; ℂ³) ∩ L²_σ(T³)` and
`L_{ε,u} V = λV`.  The proof is the one of the paper:

1. `V ∈ H¹` and `Div V = 0` (`FastDynamo/Finish/AxialRecoveredField.lean`), so
   `F = λV - ε ΔV - curl (u × V)` is defined in `H⁻¹` (`axialRecoveryResidual`);
2. `curl (u × V) = (V·∇)u - (u·∇)V`, whose coordinates are the axial lifts of
   `(h·∇⊥)u_i - (u⊥·∇⊥)b_i - 2πiK u₃ b_i` (`productVelocityCrossCurl_axialRecoveredField`);
3. `F⊥ = 0` by the horizontal eigenvalue equation (`axialRecoveryResidual_horizontal`);
4. `Div F = 0` and every term of `F` has axial index `K`, so `0 = ∂₃F₃ = 2πiK F₃` and `F = 0`
   (`axialRecoveryResidual_eq_zero`);
5. `ε ΔV = λV - curl (u × V) ∈ L²`, so `V ∈ H²` by elliptic regularity, and the `K`-th axial
   Fourier coefficient of `V` gives `b ∈ H²(T²; ℂ³)`
   (`exists_productH2ToH1_eq_axialRecoveredField`).

The conclusion for the curl-form operator is
`exists_physicalInductionEigenpair_of_horizontalEigenpair`.  The equivalent statement for the
sector amplitude `b` and the three-component operator `reducedInductionOperator` on `T²`,
`exists_reducedInductionEigenpair_of_horizontalEigenpair`, is derived from it.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

/-! ## The curl of `u × V` -/

/-- The amplitude of `(V·∇)u_i - (u·∇)V_i` for `V = e^{2πiKx₃} b`:
`∑_{l<2} b_l ∂_l u_i - ∑_{l<2} u_l ∂_l b_i - 2πiK u₃ b_i`. -/
def axialRecoveredLowerCoord (u : TransverseRealW1Inf) (K : ℤ) (h : TransverseC2H2) (i : Fin 3) :
    TransverseScalarL2 :=
  scalarMulTransverse (transverseW1InfComplexDerivCoordLInf 0 i u)
        (transverseCoordL2 0 (axialRecoveredAmplitude K h)) +
      scalarMulTransverse (transverseW1InfComplexDerivCoordLInf 1 i u)
        (transverseCoordL2 1 (axialRecoveredAmplitude K h)) -
    (scalarMulTransverse (transverseW1InfComplexValueCoordLInf 0 u)
          (transverseCoordL2 i (axialRecoveredAmplitudeDeriv K h 0)) +
        scalarMulTransverse (transverseW1InfComplexValueCoordLInf 1 u)
          (transverseCoordL2 i (axialRecoveredAmplitudeDeriv K h 1)) +
      scalarMulTransverse (transverseW1InfComplexValueCoordLInf 2 u)
        (axialMultiplier K • transverseCoordL2 i (axialRecoveredAmplitude K h)))

/-- The coordinates of `(V·∇)u - (u·∇)V` have axial index `K`. -/
theorem productTransportStretchingCoord_axialRecoveredField (u : TransverseRealW1Inf) (K : ℤ)
    (h : TransverseC2H2) (i : Fin 3) :
    productTransportStretchingCoord u (axialRecoveredField K h) i =
      scalarAxialLiftL2 K (axialRecoveredLowerCoord u K h i) := by
  rw [productTransportStretchingCoord, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [productScalarH1Embedding_axialRecoveredField,
    productScalarPartialFromH1_axialRecoveredField]
  rw [axialRecoveredLowerCoord, map_sub, map_add, map_add, map_add, ← scalarMul_axialLift,
    ← scalarMul_axialLift, ← scalarMul_axialLift, ← scalarMul_axialLift, ← scalarMul_axialLift]
  change _ + _ + 0 - _ = _
  rw [add_zero]
  rfl

/-- **`curl (u × V) = (V·∇)u - (u·∇)V`** in coordinates, for `V = e^{2πiKx₃}(h, b₃)`. -/
theorem productVelocityCrossCurl_axialRecoveredField (u : TransverseRealW1Inf)
    (hdiv : IsTransverseDivergenceFree u) {K : ℤ} (hK : K ≠ 0) (h : TransverseC2H2) (i : Fin 3) :
    productCoordL2 i (productVelocityCrossCurl u (axialRecoveredField K h)) =
      scalarAxialLiftL2 K (axialRecoveredLowerCoord u K h i) := by
  rw [productVelocityCrossCurl_eq_of_divergenceFree u hdiv _
      (productDivergenceFromH1_axialRecoveredField hK h),
    productTransportStretching, productCoordL2_productC3OfFun,
    productTransportStretchingCoord_axialRecoveredField]

/-- The coordinates of the stretching term `(h·∇⊥)u⊥` of `A_{ε,K}h`. -/
theorem transverseCoordL2_horizontalInductionStretching (u : TransverseRealW1Inf) (K : ℤ)
    (h : TransverseC2H2) (j : Fin 2) :
    transverseCoordL2 j (horizontalInductionStretching u h) =
      scalarMulTransverse (transverseW1InfComplexDerivCoordLInf 0 j.castSucc u)
          (transverseCoordL2 (0 : Fin 2).castSucc (axialRecoveredAmplitude K h)) +
        scalarMulTransverse (transverseW1InfComplexDerivCoordLInf 1 j.castSucc u)
          (transverseCoordL2 (1 : Fin 2).castSucc (axialRecoveredAmplitude K h)) := by
  have hterm : ∀ l : Fin 2, transverseCoordL2 j
      (vectorScalarMulTransverseC2 (transverseW1InfHorizontalDerivLInf l u)
        (transverseCoordL2 l (transverseH2Embedding h))) =
      scalarMulTransverse (transverseW1InfComplexDerivCoordLInf l j.castSucc u)
        (transverseCoordL2 l.castSucc (axialRecoveredAmplitude K h)) := fun l ↦ by
    rw [transverseW1InfHorizontalDerivLInf_apply, ← horizontalProjL2_vectorScalarMulTransverse,
      transverseCoordL2_horizontalProjL2, transverseCoordL2_vectorScalarMulTransverse,
      axialRecoveredAmplitude, transverseCoordL2_transverseSnocL2_castSucc]
    rfl
  rw [horizontalInductionStretching_apply, Fin.sum_univ_two, map_add, hterm, hterm]

/-- The coordinates of the transport term `u⊥·∇⊥h` of `A_{ε,K}h`. -/
theorem transverseCoordL2_horizontalInductionTransport (u : TransverseRealW1Inf) (K : ℤ)
    (h : TransverseC2H2) (j : Fin 2) :
    transverseCoordL2 j (horizontalInductionTransport u h) =
      scalarMulTransverse (transverseW1InfComplexValueCoordLInf (0 : Fin 2).castSucc u)
          (transverseCoordL2 j.castSucc (axialRecoveredAmplitudeDeriv K h 0)) +
        scalarMulTransverse (transverseW1InfComplexValueCoordLInf (1 : Fin 2).castSucc u)
          (transverseCoordL2 j.castSucc (axialRecoveredAmplitudeDeriv K h 1)) := by
  have hterm : ∀ l : Fin 2, transverseCoordL2 j
      (scalarVectorMulTransverseC2 (transverseW1InfComplexValueCoordLInf l.castSucc u)
        (transverseVecDerivFromH2 (Fin 2) l h)) =
      scalarMulTransverse (transverseW1InfComplexValueCoordLInf l.castSucc u)
        (transverseCoordL2 j.castSucc (axialRecoveredAmplitudeDeriv K h l)) := fun l ↦ by
    rw [axialRecoveredAmplitudeDeriv, transverseCoordL2_transverseSnocL2_castSucc]
    exact transverseCoordL2_scalarVectorMulTransverseVec _ _ j
  rw [horizontalInductionTransport_apply, Fin.sum_univ_two, map_add, hterm, hterm]

/-- The coordinates of the axial transport term `2πiK u₃h` of `A_{ε,K}h`. -/
theorem transverseCoordL2_horizontalInductionAxialTransport (u : TransverseRealW1Inf) (K : ℤ)
    (h : TransverseC2H2) (j : Fin 2) :
    transverseCoordL2 j (horizontalInductionAxialTransport u K h) =
      scalarMulTransverse (transverseW1InfComplexValueCoordLInf 2 u)
        (axialMultiplier K • transverseCoordL2 j.castSucc (axialRecoveredAmplitude K h)) := by
  rw [horizontalInductionAxialTransport_apply, map_smul, map_smul, axialRecoveredAmplitude,
    transverseCoordL2_transverseSnocL2_castSucc]
  exact congrArg (axialMultiplier K • ·) (transverseCoordL2_scalarVectorMulTransverseVec _ _ j)

/-- The coordinates of `A_{ε,K}h` are `ε(Δ⊥ - (2πK)²)h_j` plus the amplitude of
`(V·∇)u_j - (u·∇)V_j`. -/
theorem transverseCoordL2_horizontalInductionAction (u : TransverseRealW1Inf) (ε : ℝ) (K : ℤ)
    (h : TransverseC2H2) (j : Fin 2) :
    transverseCoordL2 j (horizontalInductionAction u ε K h) =
      (ε : ℂ) • (transverseCoordL2 j (transverseVecLaplacianFromH2 (Fin 2) h) -
          (2 * Real.pi * K : ℂ) ^ 2 • transverseCoordL2 j (transverseH2Embedding h)) +
        axialRecoveredLowerCoord u K h j.castSucc := by
  have hlower : axialRecoveredLowerCoord u K h j.castSucc =
      transverseCoordL2 j (horizontalInductionStretching u h) -
        (transverseCoordL2 j (horizontalInductionTransport u h) +
          transverseCoordL2 j (horizontalInductionAxialTransport u K h)) := by
    rw [transverseCoordL2_horizontalInductionStretching u K,
      transverseCoordL2_horizontalInductionTransport u K,
      transverseCoordL2_horizontalInductionAxialTransport]
    rfl
  have haction : horizontalInductionAction u ε K h =
      (ε : ℂ) • horizontalInductionDiffusion K h - horizontalInductionTransport u h -
        horizontalInductionAxialTransport u K h + horizontalInductionStretching u h := rfl
  rw [hlower, haction, horizontalInductionDiffusion_apply, map_add, map_sub, map_sub, map_smul,
    map_sub, map_smul]
  abel

/-! ## The residual `F = λV - ε ΔV - curl (u × V)` -/

/-- The distribution `F = λV - ε ΔV - curl (u × V) ∈ H⁻¹(T³; ℂ³)` of the proof of
`lem:axial-recovery`. -/
def axialRecoveryResidual (u : TransverseRealW1Inf) (ε : ℝ) (K : ℤ) (lam : ℂ)
    (h : TransverseC2H2) : ProductC3HMinus1 :=
  lam • productL2ToHMinus1 (productH1Embedding (axialRecoveredField K h)) -
    productCurlFormAction u ε (axialRecoveredField K h)

/-- The entries of `F`: they vanish for `k ≠ K`, and for `k = K` they are
`(λ + 4π²ε(|n|² + K²)) b̂_i(n)` minus the coefficient of `(V·∇)u_i - (u·∇)V_i`, over the
weight. -/
theorem axialRecoveryResidual_apply (u : TransverseRealW1Inf)
    (hdiv : IsTransverseDivergenceFree u) (ε : ℝ) {K : ℤ} (hK : K ≠ 0) (lam : ℂ)
    (h : TransverseC2H2) (i : Fin 3) (k : ℤ) (n : TransverseFrequency) :
    axialRecoveryResidual u ε K lam h i k n =
      if k = K then
        ((lam + (ε : ℂ) * (productFrequencyEnergy n K : ℂ)) *
            transverseScalarCoeffCLM n (transverseCoordL2 i (axialRecoveredAmplitude K h)) -
          transverseScalarCoeffCLM n (axialRecoveredLowerCoord u K h i)) /
            (productH1Weight n k : ℂ)
      else 0 := by
  have hentry : axialRecoveryResidual u ε K lam h i k n =
      lam * productL2ToHMinus1 (productH1Embedding (axialRecoveredField K h)) i k n -
        ((ε : ℂ) * productLaplacianToHMinus1 (axialRecoveredField K h) i k n +
          productWeakCurlToHMinus1 (productCrossWithVelocity u
            (productH1Embedding (axialRecoveredField K h))) i k n) := rfl
  have hV : productCoeffCLM n k i (productH1Embedding (axialRecoveredField K h)) =
      if k = K then
        transverseScalarCoeffCLM n (transverseCoordL2 i (axialRecoveredAmplitude K h)) else 0 := by
    rw [← productScalarFourierAnalysisNested_coord_eq_productCoeffCLM,
      productCoordL2_productH1Embedding, productScalarH1Embedding_axialRecoveredField,
      productScalarFourierAnalysisNested_scalarAxialLift]
  have hcurl : productCoeffCLM n k i (productVelocityCrossCurl u (axialRecoveredField K h)) =
      if k = K then transverseScalarCoeffCLM n (axialRecoveredLowerCoord u K h i) else 0 := by
    rw [← productScalarFourierAnalysisNested_coord_eq_productCoeffCLM,
      productVelocityCrossCurl_axialRecoveredField u hdiv hK,
      productScalarFourierAnalysisNested_scalarAxialLift]
  rw [hentry, productWeakCurlToHMinus1_crossWithVelocity, productL2ToHMinus1_apply,
    productLaplacianToHMinus1_apply, productL2ToHMinus1_apply, hV, hcurl]
  by_cases hk : k = K
  · subst hk
    simp only [ite_true]
    ring
  · simp [hk]

/-- **`F⊥ = 0`** by the horizontal eigenvalue equation `A_{ε,K}h = λh`. -/
theorem axialRecoveryResidual_horizontal (u : TransverseRealW1Inf)
    (hdiv : IsTransverseDivergenceFree u) {ε : ℝ} {K : ℤ} (hK : K ≠ 0) {lam : ℂ}
    {h : TransverseC2H2}
    (heigen : horizontalInductionAction u ε K h = lam • transverseH2Embedding h) (j : Fin 2) :
    axialRecoveryResidual u ε K lam h j.castSucc = 0 := by
  refine lp.ext (funext fun k ↦ lp.ext (funext fun n ↦ ?_))
  rw [axialRecoveryResidual_apply u hdiv ε hK]
  change _ = (0 : ℂ)
  split_ifs with hk
  · have hcoord := transverseCoordL2_horizontalInductionAction u ε K h j
    rw [heigen, map_smul] at hcoord
    have hn := congrArg (transverseScalarCoeffCLM n) hcoord
    have hlaplacian : transverseScalarCoeffCLM n
        (transverseCoordL2 j (transverseVecLaplacianFromH2 (Fin 2) h)) =
        -(transverseFrequencyEnergy n : ℂ) *
          transverseScalarCoeffCLM n (transverseCoordL2 j (transverseH2Embedding h)) :=
      transverseCoeffCLM_transverseLaplacianFromH2 h n j
    rw [map_smul, map_add, map_smul, map_sub, map_smul, hlaplacian] at hn
    simp only [smul_eq_mul] at hn
    have henergy : (productFrequencyEnergy n K : ℂ) =
        (transverseFrequencyEnergy n : ℂ) + (2 * Real.pi * K : ℂ) ^ 2 := by
      rw [productFrequencyEnergy, transverseFrequencyEnergy]
      push_cast
      ring
    rw [axialRecoveredAmplitude, transverseCoordL2_transverseSnocL2_castSucc, henergy]
    refine div_eq_zero_iff.2 (Or.inl ?_)
    linear_combination hn
  · rfl

/-- **`F = 0`.**  Since `Div V = 0` and `Div curl = 0`, also `Div F = 0`.  With `F⊥ = 0` this
leaves `∂₃F₃ = 0`, and `∂₃F₃ = 2πiK F₃` because `F` has axial index `K ≠ 0`. -/
theorem axialRecoveryResidual_eq_zero (u : TransverseRealW1Inf)
    (hdiv : IsTransverseDivergenceFree u) {ε : ℝ} {K : ℤ} (hK : K ≠ 0) {lam : ℂ}
    {h : TransverseC2H2}
    (heigen : horizontalInductionAction u ε K h = lam • transverseH2Embedding h) :
    axialRecoveryResidual u ε K lam h = 0 := by
  have h0 : axialRecoveryResidual u ε K lam h 0 = 0 :=
    axialRecoveryResidual_horizontal u hdiv hK heigen 0
  have h1 : axialRecoveryResidual u ε K lam h 1 = 0 :=
    axialRecoveryResidual_horizontal u hdiv hK heigen 1
  have hV := productDivergenceFromH1_axialRecoveredField hK h
  have hdivF : productHMinus1Divergence (axialRecoveryResidual u ε K lam h) = 0 := by
    rw [axialRecoveryResidual, map_sub, map_smul, productHMinus1Divergence_l2 hV,
      productHMinus1Divergence_curlFormAction u ε hV, smul_zero, sub_zero]
  have h2 : axialRecoveryResidual u ε K lam h 2 = 0 := by
    refine lp.ext (funext fun k ↦ lp.ext (funext fun n ↦ ?_))
    change _ = (0 : ℂ)
    by_cases hk : k = K
    · subst hk
      have hn := congrArg (fun a : ProductScalarHMinus2 ↦ a k n) hdivF
      simp only [productHMinus1Divergence_apply, h0, h1] at hn
      have hsum : productPartialSymbol 0 n k * 0 + productPartialSymbol 1 n k * 0 +
          productPartialSymbol 2 n k * axialRecoveryResidual u ε k lam h 2 k n = 0 :=
        (div_eq_zero_iff.1 hn).resolve_right (productH1Weight_ne_zero n k)
      rw [mul_zero, mul_zero, zero_add, zero_add] at hsum
      exact (mul_eq_zero.1 hsum).resolve_left (axialMultiplier_ne_zero hK)
    · rw [axialRecoveryResidual_apply u hdiv ε hK, ite_eq_right hk]
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ## Regularity and the eigenvalue equation -/

/-- The eigenvalue equation `ε ΔV + curl (u × V) = λV` in `H⁻¹`. -/
theorem productCurlFormAction_axialRecoveredField (u : TransverseRealW1Inf)
    (hdiv : IsTransverseDivergenceFree u) {ε : ℝ} {K : ℤ} (hK : K ≠ 0) {lam : ℂ}
    {h : TransverseC2H2}
    (heigen : horizontalInductionAction u ε K h = lam • transverseH2Embedding h) :
    productCurlFormAction u ε (axialRecoveredField K h) =
      lam • productL2ToHMinus1 (productH1Embedding (axialRecoveredField K h)) :=
  (sub_eq_zero.1 (axialRecoveryResidual_eq_zero u hdiv hK heigen)).symm

/-- **`V ∈ H²(T³; ℂ³)`**: since `u × V ∈ H¹`, `ε ΔV = λV - curl (u × V) ∈ L²`, and elliptic
regularity applies. -/
theorem exists_productH2ToH1_eq_axialRecoveredField (u : TransverseRealW1Inf)
    (hdiv : IsTransverseDivergenceFree u) {ε : ℝ} (hε : 0 < ε) {K : ℤ} (hK : K ≠ 0) {lam : ℂ}
    {h : TransverseC2H2}
    (heigen : horizontalInductionAction u ε K h = lam • transverseH2Embedding h) :
    ∃ B : ProductC3H2, productH2ToH1 B = axialRecoveredField K h := by
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have heq := productCurlFormAction_axialRecoveredField u hdiv hK heigen
  change (ε : ℂ) • productLaplacianToHMinus1 (axialRecoveredField K h) +
    productWeakCurlToHMinus1 (productCrossWithVelocity u
      (productH1Embedding (axialRecoveredField K h))) = _ at heq
  rw [productWeakCurlToHMinus1_crossWithVelocity, ← eq_sub_iff_add_eq] at heq
  refine exists_productH2ToH1_eq_of_laplacian_eq (g := (ε : ℂ)⁻¹ •
    (lam • productH1Embedding (axialRecoveredField K h) -
      productVelocityCrossCurl u (axialRecoveredField K h))) ?_
  rw [map_smul, map_sub, map_smul, ← heq, smul_smul, inv_mul_cancel₀ hε', one_smul]

/-- **`lem:axial-recovery`** (Lemma 8.1).

Let `ε > 0`, `K ∈ ℤ \ {0}`, let `u` be a divergence-free `x₃`-independent `W^{1,∞}` velocity,
and let `0 ≠ h ∈ H²(T²; ℂ²)` satisfy `A_{ε,K}h = λh`.  Then there is `b ∈ H²(T²; ℂ³)` with
`b⊥ = h` and `b₃ = -Div⊥h/(2πiK)` such that `V = e^{2πiKx₃} b ∈ H²(T³; ℂ³)` is divergence-free,
`V ≠ 0`, and `L_{ε,u}V = ε ΔV + curl (u × V) = λV`. -/
theorem exists_physicalInductionEigenpair_of_horizontalEigenpair
    (u : TransverseRealW1Inf) (hdiv : IsTransverseDivergenceFree u) {ε : ℝ} (hε : 0 < ε)
    {K : ℤ} (hK : K ≠ 0) {lam : ℂ} {h : TransverseC2H2}
    (hpair : (horizontalInductionOperator u ε K).IsEigenpair lam h) :
    ∃ b : TransverseC3H2,
      horizontalProjH2 b = h ∧
        transverseCoordL2 (2 : Fin 3) (transverseH2Embedding b) = axialRecoveredComponent K h ∧
        productDivergenceFromH2 (axialLiftH2 K b) = 0 ∧
        (productPhysicalInductionOperator u ε).IsEigenpair lam (axialLiftH2 K b) := by
  obtain ⟨hne, heigen⟩ := hpair
  have heigen' : horizontalInductionAction u ε K h = lam • transverseH2Embedding h := heigen
  have hne' : transverseH2Embedding h ≠ 0 := hne
  obtain ⟨B, hB⟩ := exists_productH2ToH1_eq_axialRecoveredField u hdiv hε hK heigen'
  have hBfield : productH2Embedding B = axialLiftL2 K (axialRecoveredAmplitude K h) := by
    rw [← productH1Embedding_productH2ToH1, hB, productH1Embedding_axialRecoveredField]
  have hb : transverseH2Embedding (axialSectorProjH2 K B) = axialRecoveredAmplitude K h := by
    rw [transverseH2Embedding_axialSectorProjH2, hBfield, axialSectorProjL2_axialLiftL2,
      ite_eq_left rfl]
  have hlift : axialLiftH2 K (axialSectorProjH2 K B) = B := by
    apply productH2Embedding_injective
    rw [hBfield, ← hb]
    rfl
  have hproj : horizontalProjL2 (axialRecoveredAmplitude K h) = transverseH2Embedding h :=
    horizontalProjL2_transverseSnocL2 _ _
  refine ⟨axialSectorProjH2 K B, ?_, ?_, ?_, ?_⟩
  · apply transverseH2Embedding_injective
    rw [transverseH2Embedding_horizontalProjH2, hb, hproj]
  · rw [hb, axialRecoveredAmplitude, transverseCoordL2_transverseSnocL2_last]
  · rw [hlift, ← productDivergenceFromH1_productH2ToH1, hB,
      productDivergenceFromH1_axialRecoveredField hK]
  · rw [hlift]
    constructor
    · intro hzero
      have hzero' : productL2ToHMinus2 (productH2Embedding B) = 0 := hzero
      rw [← map_zero productL2ToHMinus2] at hzero'
      have hlift0 := productL2ToHMinus2_injective hzero'
      rw [hBfield, ← map_zero (axialLiftL2 K)] at hlift0
      have hamplitude := (axialLiftL2 K).injective hlift0
      rw [hamplitude, map_zero] at hproj
      exact hne' hproj.symm
    · change productPhysicalInductionAction u ε B = lam • productL2ToHMinus2 (productH2Embedding B)
      rw [← productHMinus1ToHMinus2_curlFormAction, hB,
        productCurlFormAction_axialRecoveredField u hdiv hK heigen', map_smul,
        productHMinus1ToHMinus2_l2, ← hB, productH1Embedding_productH2ToH1]

/-- **`lem:axial-recovery` for the sector amplitude.**  Under the hypotheses of
`exists_physicalInductionEigenpair_of_horizontalEigenpair` the amplitude `b = (h, b₃)` is an
eigenvector of the three-component operator `reducedInductionOperator u ε K` on `T²` with
eigenvalue `λ`, its sector divergence `Div⊥b⊥ + 2πiK b₃` vanishes, and
`V = e^{2πiKx₃} b` is divergence-free. -/
theorem exists_reducedInductionEigenpair_of_horizontalEigenpair
    (u : TransverseRealW1Inf) (hdiv : IsTransverseDivergenceFree u) {ε : ℝ} (hε : 0 < ε)
    {K : ℤ} (hK : K ≠ 0) {lam : ℂ} {h : TransverseC2H2}
    (hpair : (horizontalInductionOperator u ε K).IsEigenpair lam h) :
    ∃ b : TransverseC3H2,
      (reducedInductionOperator u ε K).IsEigenpair lam b ∧
        horizontalProjH2 b = h ∧
        transverseCoordL2 (2 : Fin 3) (transverseH2Embedding b) =
          axialRecoveredComponent K h ∧
        fixedSectorDivergence K b = 0 ∧
        productDivergenceFromH2 (axialLiftH2 K b) = 0 := by
  obtain ⟨b, hproj, hthird, hdivB, heigen⟩ :=
    exists_physicalInductionEigenpair_of_horizontalEigenpair u hdiv hε hK hpair
  refine ⟨b, ?_, hproj, hthird, ?_, hdivB⟩
  · exact (productInductionEigenpair_axialLiftH2_iff_reduced u ε K lam b).1
      (productInductionEigenpair_of_physical u hdiv ε lam (axialLiftH2 K b) hdivB heigen)
  · rw [productDivergenceFromH2_axialLiftH2, ← map_zero (scalarAxialLiftL2 K)] at hdivB
    exact (scalarAxialLiftL2 K).injective hdivB

end

end FastDynamo
