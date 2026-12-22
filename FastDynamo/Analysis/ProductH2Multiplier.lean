/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Analysis.InductionCurl
public import FastDynamo.Analysis.ProductH2DenseEmbedding

/-!
# Fourier multipliers from `L²` to `H²` on the product torus

Two facts on Fourier multipliers for `ℂ³`-valued fields, used for the resolvent of `εΔ` and for
the relative bound of `B ↦ curl (u × B)` in the paper's Lemma A.1.

* `norm_productC3L2_le_of_coeff_le`: if every Fourier coefficient of `f` is bounded by `C` times
  the corresponding coefficient of `g`, then `‖f‖₂ ≤ C ‖g‖₂` (Parseval).
* `exists_productH2_coeff_eq_mul`: a multiplier `σ` with `(1 + 4π²|ξ|²) |σ(ξ)| ≤ C` maps `L²` into
  `H²`.
* `norm_productDerivFromH2_le`: `‖∂_l B‖₂ ≤ η ‖ΔB‖₂ + η⁻¹ ‖B‖₂` for every `η > 0`.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open MeasureTheory

/-! ## Parseval -/

/-- The squared `L²` norm of a vector field is the sum of those of its coordinates. -/
theorem norm_sq_productC3L2_eq_sum_coord (V : ProductC3L2) :
    ‖V‖ ^ 2 = ∑ i, ‖productCoordL2 i V‖ ^ 2 := by
  have h : inner ℂ V V = ∑ i, inner ℂ (productCoordL2 i V) (productCoordL2 i V) := by
    simp only [L2.inner_def]
    rw [← integral_finsetSum _ fun i _ ↦ L2.integrable_inner _ _]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 fun i : Fin 3 ↦
      (EuclideanSpace.proj (𝕜 := ℂ) i).coeFn_compLpL (p := 2) (μ := productMeasure) V] with x hx
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (productCoordL2 i V : ProductTorus3 → ℂ) x = V x i from hx i]
  have h' := congrArg Complex.re h
  rw [Complex.re_sum] at h'
  simpa only [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] using h'

/-- **Comparison of Fourier coefficients.**  If every coefficient of `f` is bounded by `C` times
the corresponding coefficient of `g`, then `‖f‖₂ ≤ C ‖g‖₂`. -/
theorem norm_productC3L2_le_of_coeff_le {f g : ProductC3L2} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n k i, ‖productCoeffCLM n k i f‖ ≤ C * ‖productCoeffCLM n k i g‖) :
    ‖f‖ ≤ C * ‖g‖ := by
  have hcoord : ∀ i, ‖productCoordL2 i f‖ ≤ C * ‖productCoordL2 i g‖ := by
    intro i
    have hle : ‖productScalarFourierAnalysisFlat (productCoordL2 i f)‖ ≤
        ‖(C : ℂ) • productScalarFourierAnalysisFlat (productCoordL2 i g)‖ := by
      refine lp.norm_mono two_ne_zero fun m ↦ ?_
      have hm := h (Fin.init m) (m (Fin.last 2)) i
      rw [productCoeffCLM_eq_flatCoordAnalysis, productCoeffCLM_eq_flatCoordAnalysis,
        Fin.snoc_init_self] at hm
      rwa [lp.coeFn_smul, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hC]
    rwa [norm_smul, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, Complex.norm_real,
      Real.norm_of_nonneg hC] at hle
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).1 ?_
  rw [mul_pow, norm_sq_productC3L2_eq_sum_coord, norm_sq_productC3L2_eq_sum_coord, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2

/-! ## Multipliers into `H²` -/

/-- **Multipliers that gain two derivatives.**  If `(1 + 4π²|ξ|²) |σ(ξ)| ≤ C`, then the Fourier
multiplier `σ` maps `L²` into `H²`. -/
theorem exists_productH2_coeff_eq_mul {σ : TransverseFrequency → ℤ → ℂ} {C : ℝ}
    (hσ : ∀ n k, productH2Weight n k * ‖σ n k‖ ≤ C) (f : ProductC3L2) :
    ∃ B : ProductC3H2, ∀ n k i,
      productCoeffCLM n k i (productH2Embedding B) = σ n k * productCoeffCLM n k i f := by
  have hC : 0 < C + 1 := by
    have h := hσ 0 0
    have h' := mul_nonneg (productH2Weight_pos 0 0).le (norm_nonneg (σ 0 0))
    linarith
  have hnorm : ‖((C + 1 : ℝ) : ℂ)‖ = C + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hC.le]
  have hC0 : ((C + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  have hw : ∀ k n, ‖(productH2Weight n k : ℂ) * σ n k / ((C + 1 : ℝ) : ℂ)‖ ≤ 1 := fun k n ↦ by
    rw [norm_div, norm_mul, hnorm, Complex.norm_real,
      Real.norm_of_nonneg (productH2Weight_pos n k).le, div_le_one hC]
    linarith [hσ n k]
  have h1 : ∀ k n, ‖σ n k / ((C + 1 : ℝ) : ℂ)‖ ≤ 1 := fun k n ↦ by
    rw [norm_div, hnorm, div_le_one hC]
    have h₁ : 1 ≤ productH2Weight n k := by
      rw [productH2Weight_eq_one_add_energy]
      linarith [productFrequencyEnergy_nonneg n k]
    nlinarith [hσ n k, norm_nonneg (σ n k)]
  obtain ⟨g, hg⟩ : ∃ g : ProductC3L2, ∀ n k i,
      productCoeffCLM n k i g = σ n k * productCoeffCLM n k i f := by
    refine ⟨productC3L2FourierSynthesisForDensity (((C + 1 : ℝ) : ℂ) •
      mapWeightedProductCoeff (nestedScalarMultiplier _ h1) (productC3FourierAnalysis f)),
      fun n k i ↦ ?_⟩
    rw [map_smul, map_smul, productCoeffCLM_productC3L2FourierSynthesisForDensity,
      mapWeightedProductCoeff_apply, nestedScalarMultiplier_apply, productC3FourierAnalysis_apply,
      smul_eq_mul]
    field_simp
  refine ⟨⟨(g, ((C + 1 : ℝ) : ℂ) • mapWeightedProductCoeff (nestedScalarMultiplier _ hw)
    (productC3FourierAnalysis f)), (mem_productH2Submodule_iff _ _).2 fun n k i ↦ ?_⟩, hg⟩
  rw [hg]
  change ((C + 1 : ℝ) : ℂ) * ((mapWeightedProductCoeff (nestedScalarMultiplier _ hw)
    (productC3FourierAnalysis f) i) k n) = _
  rw [mapWeightedProductCoeff_apply, nestedScalarMultiplier_apply, productC3FourierAnalysis_apply]
  field_simp

/-! ## Interpolation of first derivatives -/

/-- The Fourier coefficients of `∂_l B`. -/
theorem productCoeffCLM_productDerivFromH2 (l : Fin 3) (B : ProductC3H2) (n : TransverseFrequency)
    (k : ℤ) (i : Fin 3) :
    productCoeffCLM n k i (productDerivFromH2 l B) =
      (2 * Real.pi * Complex.I * ((Fin.snoc n k : FlatTorus3Frequency) l : ℂ)) *
        productCoeffCLM n k i (productH2Embedding B) := by
  rw [productCoeffCLM_eq_flatCoordAnalysis, productCoeffCLM_eq_flatCoordAnalysis]
  exact hasProductFlatDerivative_productDerivFromH2 B l i (Fin.snoc n k)

/-- **Interpolation of the first derivatives**: `‖∂_l B‖₂ ≤ η ‖ΔB‖₂ + η⁻¹ ‖B‖₂` for every
`η > 0`.  At the frequency `ξ` this is `2π|ξ_l| ≤ η 4π²|ξ|² + η⁻¹`. -/
theorem norm_productDerivFromH2_le {η : ℝ} (hη : 0 < η) (l : Fin 3) (B : ProductC3H2) :
    ‖productDerivFromH2 l B‖ ≤
      η * ‖productLaplacianFromH2 B‖ + η⁻¹ * ‖productH2Embedding B‖ := by
  have hkey : ‖productDerivFromH2 l B‖ ≤ 1 * ‖(-(η : ℂ)) • productLaplacianFromH2 B +
      ((η⁻¹ : ℝ) : ℂ) • productH2Embedding B‖ := by
    refine norm_productC3L2_le_of_coeff_le zero_le_one fun n k i ↦ ?_
    have hE := productFrequencyEnergy_nonneg n k
    rw [productCoeffCLM_productDerivFromH2, map_add, map_smul, map_smul,
      productCoeffCLM_productLaplacianFromH2, smul_eq_mul, smul_eq_mul, one_mul,
      show -(η : ℂ) * (-(productFrequencyEnergy n k : ℂ) *
          productCoeffCLM n k i (productH2Embedding B)) +
            ((η⁻¹ : ℝ) : ℂ) * productCoeffCLM n k i (productH2Embedding B) =
          ((η * productFrequencyEnergy n k + η⁻¹ : ℝ) : ℂ) *
            productCoeffCLM n k i (productH2Embedding B) by push_cast; ring,
      norm_mul, norm_mul (((η * productFrequencyEnergy n k + η⁻¹ : ℝ) : ℂ))]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    set x : ℝ := ((Fin.snoc n k : FlatTorus3Frequency) l : ℝ)
    have hx : x ^ 2 ≤ (∑ j, (n j : ℝ) ^ 2) + (k : ℝ) ^ 2 := by
      have h : (∑ j, (n j : ℝ) ^ 2) + (k : ℝ) ^ 2 =
          ∑ j, ((Fin.snoc n k : FlatTorus3Frequency) j : ℝ) ^ 2 := by
        rw [Fin.sum_univ_castSucc (fun j ↦ ((Fin.snoc n k : FlatTorus3Frequency) j : ℝ) ^ 2)]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [h]
      exact Finset.single_le_sum
        (f := fun j ↦ ((Fin.snoc n k : FlatTorus3Frequency) j : ℝ) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l)
    have hnorm : ‖2 * (Real.pi : ℂ) * Complex.I * ((Fin.snoc n k : FlatTorus3Frequency) l : ℂ)‖ =
        2 * Real.pi * |x| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_two,
        Real.norm_of_nonneg Real.pi_pos.le, mul_one, Complex.norm_intCast]
    rw [hnorm]
    have ht : (2 * Real.pi * |x|) ^ 2 ≤ productFrequencyEnergy n k := by
      rw [mul_pow, sq_abs, productFrequencyEnergy]
      gcongr
    have hη' : η * η⁻¹ = 1 := mul_inv_cancel₀ hη.ne'
    have hsq : 0 ≤ (η * (2 * Real.pi * |x|) - 1) ^ 2 * η⁻¹ := by positivity
    have hexp : (η * (2 * Real.pi * |x|) - 1) ^ 2 * η⁻¹ =
        η * (2 * Real.pi * |x|) ^ 2 - 2 * (2 * Real.pi * |x|) + η⁻¹ := by
      field_simp
      ring
    have ht0 : 0 ≤ 2 * Real.pi * |x| := by positivity
    nlinarith [mul_le_mul_of_nonneg_left ht hη.le]
  rw [one_mul] at hkey
  refine hkey.trans ((norm_add_le _ _).trans ?_)
  rw [norm_smul, norm_smul, norm_neg, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hη.le, Real.norm_of_nonneg (inv_pos.2 hη).le]

end

end FastDynamo
