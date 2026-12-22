/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Operator.Compatibility

/-!
# The induction operator in curl form between `H¹` and `H⁻¹`

For `V ∈ H¹(T³; ℂ³)` the terms `λV`, `ε ΔV` and `curl (u × V)` of the eigenvalue equation lie in
`H⁻¹(T³; ℂ³)`, the space in which the proof of `lem:axial-recovery` (Lemma 8.1) argues.  This
module provides it as a Fourier model, `ProductC3HMinus1`: a distribution with Fourier
coefficients `f̂(ξ)`, `ξ = 2π(n, k)`, is stored as `f̂(ξ) / √(1 + |ξ|²)`.

* `productL2ToHMinus1`, `productWeakCurlToHMinus1`, `productLaplacianToHMinus1`: the embedding
  `L² ⊂ H⁻¹`, the distributional curl `L² → H⁻¹` and the Laplacian `H¹ → H⁻¹`;
* `productCurlFormAction u ε V = ε ΔV + curl (u × V)` for `V ∈ H¹`;
* `productHMinus1Divergence : H⁻¹(ℂ³) → H⁻²`, with `Div curl = 0` and
  `Div ΔV = 0` for `Div V = 0`;
* `productWeakCurlToHMinus1_crossWithVelocity`: `curl (u × V)` is the `L²` field
  `productVelocityCrossCurl u V`;
* `exists_productH2ToH1_eq_of_laplacian_eq`: elliptic regularity, `V ∈ H¹` and `ΔV ∈ L²` give
  `V ∈ H²`;
* `productHMinus1ToHMinus2_curlFormAction`: for `B ∈ H²` the action agrees with
  `productPhysicalInductionAction u ε B`.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

/-! ## The space `H⁻¹(T³; ℂ³)` -/

/-- `H⁻¹(T² × T¹; ℂ³)`: three coefficient arrays `f̂(ξ) / √(1 + |ξ|²)` in `ℓ²`. -/
abbrev ProductC3HMinus1 := WeightedProductC3Coeffs

/-- Elements of `H⁻¹` are determined by their entries. -/
theorem productC3HMinus1_ext {F G : ProductC3HMinus1} (h : ∀ i k n, F i k n = G i k n) : F = G :=
  PiLp.ext fun i ↦ lp.ext (funext fun k ↦ lp.ext (funext fun n ↦ h i k n))

/-- The embedding `L² ⊂ H⁻¹`. -/
def productL2ToHMinus1 : ProductC3L2 →L[ℂ] ProductC3HMinus1 :=
  (mapWeightedProductCoeff productScalarH1ValueCoeffMap).comp productC3FourierAnalysis

/-- The entries of the embedding `L² ⊂ H⁻¹`. -/
theorem productL2ToHMinus1_apply (W : ProductC3L2) (i : Fin 3) (k : ℤ) (n : TransverseFrequency) :
    productL2ToHMinus1 W i k n = productCoeffCLM n k i W / (productH1Weight n k : ℂ) := by
  change productScalarH1ValueCoeffMap (productC3FourierAnalysis W i) k n = _
  rw [productScalarH1ValueCoeffMap_apply, productC3FourierAnalysis_apply,
    productH1ValueFourierMultiplier]
  ring

/-- The distributional curl `L² → H⁻¹`: coordinate `i` is `∂_{i+1} W_{i+2} - ∂_{i+2} W_{i+1}`,
indices modulo `3`. -/
def productWeakCurlToHMinus1 : ProductC3L2 →L[ℂ] ProductC3HMinus1 :=
  (PiLp.continuousLinearEquiv 2 ℂ
      (fun _ : Fin 3 ↦ ProductScalarFourierL2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦
      (productScalarPartialCoeffMap (i + 1)).comp (productCoordFourierAnalysis (i + 2)) -
        (productScalarPartialCoeffMap (i + 2)).comp (productCoordFourierAnalysis (i + 1)))

/-- The entries of the distributional curl. -/
theorem productWeakCurlToHMinus1_apply (W : ProductC3L2) (i : Fin 3) (k : ℤ)
    (n : TransverseFrequency) :
    productWeakCurlToHMinus1 W i k n =
      (productPartialSymbol (i + 1) n k * productCoeffCLM n k (i + 2) W -
        productPartialSymbol (i + 2) n k * productCoeffCLM n k (i + 1) W) /
          (productH1Weight n k : ℂ) := by
  change productScalarPartialCoeffMap (i + 1) (productCoordFourierAnalysis (i + 2) W) k n -
    productScalarPartialCoeffMap (i + 2) (productCoordFourierAnalysis (i + 1) W) k n = _
  rw [productScalarPartialCoeffMap_apply, productScalarPartialCoeffMap_apply,
    productCoordFourierAnalysis_apply, productCoordFourierAnalysis_apply]
  ring

/-- The Laplacian `H¹ → H⁻¹`. -/
def productLaplacianToHMinus1 : ProductC3H1 →L[ℂ] ProductC3HMinus1 :=
  mapWeightedProductCoeff productLaplacianCoeffMap

/-- The entries of the Laplacian: `-|ξ|² V̂(ξ) / √(1 + |ξ|²)`. -/
theorem productLaplacianToHMinus1_apply (V : ProductC3H1) (i : Fin 3) (k : ℤ)
    (n : TransverseFrequency) :
    productLaplacianToHMinus1 V i k n =
      -(productFrequencyEnergy n k : ℂ) * productCoeffCLM n k i (productH1Embedding V) /
        (productH1Weight n k : ℂ) := by
  change productLaplacianCoeffMap (V i) k n = _
  have hsq : (productH2Weight n k : ℂ) = productH1Weight n k * productH1Weight n k := by
    rw [productH1Weight_mul_self, productH2Weight_eq_one_add_energy]
    push_cast
    rfl
  have hw := productH1Weight_ne_zero n k
  rw [productLaplacianCoeffMap_apply, productLaplacianFourierMultiplier,
    productCoeffCLM_productH1Embedding, hsq]
  field_simp

/-- The curl-form action `ε ΔV + curl (u × V) ∈ H⁻¹` of `V ∈ H¹`. -/
def productCurlFormAction (u : TransverseRealW1Inf) (ε : ℝ) : ProductC3H1 →L[ℂ] ProductC3HMinus1 :=
  (ε : ℂ) • productLaplacianToHMinus1 +
    productWeakCurlToHMinus1.comp ((productCrossWithVelocity u).comp productH1Embedding)

/-- `curl (u × V)` is the `L²` field given by the Leibniz rule. -/
theorem productWeakCurlToHMinus1_crossWithVelocity (u : TransverseRealW1Inf) (V : ProductC3H1) :
    productWeakCurlToHMinus1 (productCrossWithVelocity u (productH1Embedding V)) =
      productL2ToHMinus1 (productVelocityCrossCurl u V) :=
  productC3HMinus1_ext fun i k n ↦ by
    rw [productWeakCurlToHMinus1_apply, productL2ToHMinus1_apply,
      productCoeffCLM_productVelocityCrossCurl_eq]

/-! ## The divergence on `H⁻¹` -/

/-- The distributional divergence `H⁻¹(ℂ³) → H⁻²`. -/
def productHMinus1Divergence : ProductC3HMinus1 →L[ℂ] ProductScalarHMinus2 :=
  ∑ l, (productScalarPartialCoeffMap l).comp
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ProductScalarFourierL2) l)

/-- The entries of the divergence. -/
theorem productHMinus1Divergence_apply (F : ProductC3HMinus1) (k : ℤ) (n : TransverseFrequency) :
    productHMinus1Divergence F k n =
      (productPartialSymbol 0 n k * F 0 k n + productPartialSymbol 1 n k * F 1 k n +
        productPartialSymbol 2 n k * F 2 k n) / (productH1Weight n k : ℂ) := by
  have h : productHMinus1Divergence F k n =
      productScalarPartialCoeffMap 0 (F 0) k n + productScalarPartialCoeffMap 1 (F 1) k n +
        productScalarPartialCoeffMap 2 (F 2) k n := by
    rw [productHMinus1Divergence, Fin.sum_univ_three]
    rfl
  rw [h, productScalarPartialCoeffMap_apply, productScalarPartialCoeffMap_apply,
    productScalarPartialCoeffMap_apply]
  ring

/-- `Div curl W = 0`. -/
theorem productHMinus1Divergence_weakCurl (W : ProductC3L2) :
    productHMinus1Divergence (productWeakCurlToHMinus1 W) = 0 := by
  refine lp.ext (funext fun k ↦ lp.ext (funext fun n ↦ ?_))
  rw [productHMinus1Divergence_apply, productWeakCurlToHMinus1_apply,
    productWeakCurlToHMinus1_apply, productWeakCurlToHMinus1_apply]
  simp only [Fin.reduceAdd, zero_add]
  refine Eq.trans ?_ (zero_div _ : (0 : ℂ) / (productH1Weight n k : ℂ) = 0)
  congr 1
  ring

/-- The divergence of an `H¹` field vanishes exactly when `∑_l 2πi ξ_l V̂_l(ξ) = 0` for all `ξ`. -/
theorem productDivergenceFromH1_eq_zero_coeff {V : ProductC3H1}
    (hV : productDivergenceFromH1 V = 0) (n : TransverseFrequency) (k : ℤ) :
    productPartialSymbol 0 n k * productCoeffCLM n k 0 (productH1Embedding V) +
        productPartialSymbol 1 n k * productCoeffCLM n k 1 (productH1Embedding V) +
      productPartialSymbol 2 n k * productCoeffCLM n k 2 (productH1Embedding V) = 0 := by
  rw [← Fin.sum_univ_three
      (fun l ↦ productPartialSymbol l n k * productCoeffCLM n k l (productH1Embedding V)),
    ← productScalarFourierAnalysisNested_productDivergenceFromH1, hV, map_zero]
  rfl

/-- `Div V = 0` also in the sense of `H⁻²`. -/
theorem productHMinus1Divergence_l2 {V : ProductC3H1} (hV : productDivergenceFromH1 V = 0) :
    productHMinus1Divergence (productL2ToHMinus1 (productH1Embedding V)) = 0 := by
  refine lp.ext (funext fun k ↦ lp.ext (funext fun n ↦ ?_))
  have h := productDivergenceFromH1_eq_zero_coeff hV n k
  rw [productHMinus1Divergence_apply, productL2ToHMinus1_apply, productL2ToHMinus1_apply,
    productL2ToHMinus1_apply]
  change _ = (0 : ℂ)
  linear_combination (1 / (productH1Weight n k : ℂ) / (productH1Weight n k : ℂ)) * h

/-- `Div ΔV = Δ Div V = 0` for a divergence-free `V ∈ H¹`. -/
theorem productHMinus1Divergence_laplacian {V : ProductC3H1}
    (hV : productDivergenceFromH1 V = 0) :
    productHMinus1Divergence (productLaplacianToHMinus1 V) = 0 := by
  refine lp.ext (funext fun k ↦ lp.ext (funext fun n ↦ ?_))
  have h := productDivergenceFromH1_eq_zero_coeff hV n k
  rw [productHMinus1Divergence_apply, productLaplacianToHMinus1_apply,
    productLaplacianToHMinus1_apply, productLaplacianToHMinus1_apply]
  change _ = (0 : ℂ)
  linear_combination
    (-(productFrequencyEnergy n k : ℂ) / (productH1Weight n k : ℂ) / (productH1Weight n k : ℂ)) * h

/-- The curl-form action preserves divergence-free fields. -/
theorem productHMinus1Divergence_curlFormAction (u : TransverseRealW1Inf) (ε : ℝ)
    {V : ProductC3H1} (hV : productDivergenceFromH1 V = 0) :
    productHMinus1Divergence (productCurlFormAction u ε V) = 0 := by
  change productHMinus1Divergence ((ε : ℂ) • productLaplacianToHMinus1 V +
    productWeakCurlToHMinus1 (productCrossWithVelocity u (productH1Embedding V))) = 0
  rw [map_add, map_smul, productHMinus1Divergence_laplacian hV,
    productHMinus1Divergence_weakCurl, smul_zero, add_zero]

/-! ## Elliptic regularity -/

/-- **Elliptic regularity** on the torus: if `V ∈ H¹` and `ΔV = g ∈ L²` in `H⁻¹`, then `V ∈ H²`.
The weighted coefficients of `V` are `(1 + |ξ|²) V̂(ξ) = V̂(ξ) - ĝ(ξ)`. -/
theorem exists_productH2ToH1_eq_of_laplacian_eq {V : ProductC3H1} {g : ProductC3L2}
    (h : productLaplacianToHMinus1 V = productL2ToHMinus1 g) :
    ∃ B : ProductC3H2, productH2ToH1 B = V := by
  have hcoeff : ∀ n k i, -(productFrequencyEnergy n k : ℂ) *
      productCoeffCLM n k i (productH1Embedding V) = productCoeffCLM n k i g := by
    intro n k i
    have hi := congrArg (fun F : ProductC3HMinus1 ↦ F i k n) h
    simp only [productLaplacianToHMinus1_apply, productL2ToHMinus1_apply] at hi
    exact (div_left_inj' (productH1Weight_ne_zero n k)).1 hi
  have hmem : (productH1Embedding V,
      productC3FourierAnalysis (productH1Embedding V - g)) ∈ productH2Submodule := by
    rw [mem_productH2Submodule_iff]
    intro n k i
    rw [productC3FourierAnalysis_apply, map_sub, ← hcoeff, productH2Weight_eq_one_add_energy]
    push_cast
    ring
  refine ⟨⟨_, hmem⟩, productH1Embedding_injective ?_⟩
  rw [productH1Embedding_productH2ToH1]
  rfl

/-! ## Comparison with the action on `H²` -/

/-- The embedding `H⁻¹ ⊂ H⁻²`. -/
def productHMinus1ToHMinus2 : ProductC3HMinus1 →L[ℂ] ProductC3HMinus2 :=
  mapWeightedProductCoeff productScalarH1ValueCoeffMap

/-- The entries of the embedding `H⁻¹ ⊂ H⁻²`. -/
theorem productHMinus1ToHMinus2_apply (F : ProductC3HMinus1) (i : Fin 3) (k : ℤ)
    (n : TransverseFrequency) :
    productHMinus1ToHMinus2 F i k n = F i k n / (productH1Weight n k : ℂ) := by
  change productH1ValueFourierMultiplier n k * F i k n = _
  rw [productH1ValueFourierMultiplier]
  ring

/-- The embeddings `L² ⊂ H⁻¹ ⊂ H⁻²` compose to `L² ⊂ H⁻²`. -/
theorem productHMinus1ToHMinus2_l2 (W : ProductC3L2) :
    productHMinus1ToHMinus2 (productL2ToHMinus1 W) = productL2ToHMinus2 W :=
  productC3HMinus1_ext fun i k n ↦ by
    rw [productHMinus1ToHMinus2_apply, productL2ToHMinus1_apply, productL2ToHMinus2_apply,
      div_div, productH1Weight_mul_self, productH2Weight_eq_one_add_energy]
    push_cast
    rfl

/-- On `H²` the curl-form action agrees with `productPhysicalInductionAction`. -/
theorem productHMinus1ToHMinus2_curlFormAction (u : TransverseRealW1Inf) (ε : ℝ)
    (B : ProductC3H2) :
    productHMinus1ToHMinus2 (productCurlFormAction u ε (productH2ToH1 B)) =
      productPhysicalInductionAction u ε B := by
  have hlaplacian : productLaplacianToHMinus1 (productH2ToH1 B) =
      productL2ToHMinus1 (productLaplacianFromH2 B) :=
    productC3HMinus1_ext fun i k n ↦ by
      rw [productLaplacianToHMinus1_apply, productL2ToHMinus1_apply,
        productCoeffCLM_productLaplacianFromH2, productH1Embedding_productH2ToH1]
  change productHMinus1ToHMinus2 ((ε : ℂ) • productLaplacianToHMinus1 (productH2ToH1 B) +
      productWeakCurlToHMinus1
        (productCrossWithVelocity u (productH1Embedding (productH2ToH1 B)))) =
    (ε : ℂ) • productL2ToHMinus2 (productLaplacianFromH2 B) +
      productWeakCurl (productCrossWithVelocity u (productH2Embedding B))
  rw [hlaplacian, productWeakCurlToHMinus1_crossWithVelocity, map_add, map_smul,
    productHMinus1ToHMinus2_l2, productHMinus1ToHMinus2_l2,
    productWeakCurl_crossWithVelocity_eq_embedding_weakCurl]
  rfl

end

end FastDynamo
