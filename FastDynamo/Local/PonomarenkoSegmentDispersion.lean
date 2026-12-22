module

public import FastDynamo.Local.ModifiedBesselProductExpansion

/-!
# The dispersion function on the paper's segment

The proof of `lem:jump-horizontal-mode` restricts the radial parameter to `κ = ϱ(1+it)` with
`t ∈ [1/2, 3/4]` and `ϱ` sufficiently large, and derives from the product expansion
`eq:bessel-product-expansion` the quantitative form

`ϱ³ 𝒟(ϱ(1+it)) = (1+it)⁻³ + O(ϱ⁻²)`, uniformly in `t`

(the display after `eq:dispersion`).  As in the paper, subtracting the expansions of `I₀K₀` and
`I₂K₂` (`Local/ModifiedBesselProductExpansion.lean`) gives `𝒟(κ) = 1/κ³ + O(ϱ⁻⁵)`, and
multiplication by `ϱ³` gives the display.  The constants are explicit: the error is at most
`50/ϱ²`, for `ϱ ≥ 32` and `|t| ≤ 3/4`.

## Contents

* The segment point `w = 1 + it`, its real and imaginary parts and its norm.
* `norm_ponomarenkoDispersion_sub_inv_cube_le`: `‖𝒟(κ) - κ⁻³‖ ≤ 50/(Re κ)⁵`.
* `norm_ponomarenkoSegmentDispersion_sub_inv_cube_le`:
  `‖ϱ³𝒟(ϱ(1+it)) - (1+it)⁻³‖ ≤ 50/ϱ²`.
-/

@[expose] public section

noncomputable section

namespace FastDynamo

open Complex Set

/-! ## The segment point -/

/-- The segment parameter `w = 1 + i t` of the proof of `lem:jump-horizontal-mode`
(`κ = ϱ w`). -/
def ponomarenkoSegmentPoint (t : ℝ) : ℂ :=
  1 + (t : ℂ) * I

@[simp] theorem ponomarenkoSegmentPoint_re (t : ℝ) :
    (ponomarenkoSegmentPoint t).re = 1 := by
  simp [ponomarenkoSegmentPoint]

@[simp] theorem ponomarenkoSegmentPoint_im (t : ℝ) :
    (ponomarenkoSegmentPoint t).im = t := by
  simp [ponomarenkoSegmentPoint]

theorem ponomarenkoScaledSegmentPoint_re (ϱ t : ℝ) :
    (((ϱ : ℂ) * ponomarenkoSegmentPoint t).re) = ϱ := by
  simp [Complex.mul_re]

theorem ponomarenkoScaledSegmentPoint_im (ϱ t : ℝ) :
    (((ϱ : ℂ) * ponomarenkoSegmentPoint t).im) = ϱ * t := by
  simp [Complex.mul_im]

/-- The segment point is never zero: its real part is one. -/
theorem ponomarenkoSegmentPoint_ne_zero (t : ℝ) :
    ponomarenkoSegmentPoint t ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  rw [ponomarenkoSegmentPoint_re] at hre
  norm_num at hre

theorem normSq_ponomarenkoSegmentPoint (t : ℝ) :
    Complex.normSq (ponomarenkoSegmentPoint t) = 1 + t ^ 2 := by
  rw [Complex.normSq_apply, ponomarenkoSegmentPoint_re, ponomarenkoSegmentPoint_im]
  ring

theorem one_le_norm_ponomarenkoSegmentPoint (t : ℝ) :
    1 ≤ ‖ponomarenkoSegmentPoint t‖ := by
  have h := Complex.re_le_norm (ponomarenkoSegmentPoint t)
  rwa [ponomarenkoSegmentPoint_re] at h

/-- On the paper's segment the point has norm at most `5/4`. -/
theorem norm_ponomarenkoSegmentPoint_le {t : ℝ} (ht : |t| ≤ 3 / 4) :
    ‖ponomarenkoSegmentPoint t‖ ≤ 5 / 4 := by
  have hsq : ‖ponomarenkoSegmentPoint t‖ ^ 2 = 1 + t ^ 2 := by
    rw [Complex.sq_norm]
    exact normSq_ponomarenkoSegmentPoint t
  have habs := abs_le.mp ht
  have htsq : t ^ 2 ≤ 9 / 16 := by nlinarith [habs.1, habs.2]
  nlinarith [norm_nonneg (ponomarenkoSegmentPoint t), hsq, htsq]

theorem continuous_ponomarenkoSegmentPoint :
    Continuous ponomarenkoSegmentPoint := by
  unfold ponomarenkoSegmentPoint
  exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

/-! ## The expansion on the segment -/

/-- The scaled dispersion along the paper's segment, `ϱ³𝒟(ϱ(1+it))`. -/
def ponomarenkoSegmentDispersion (ϱ t : ℝ) : ℂ :=
  (ϱ : ℂ) ^ 3 * ponomarenkoDispersion ((ϱ : ℂ) * ponomarenkoSegmentPoint t)

/-- Unfolding lemma for the scaled dispersion along the segment. -/
theorem ponomarenkoSegmentDispersion_apply (ϱ t : ℝ) :
    ponomarenkoSegmentDispersion ϱ t =
      (ϱ : ℂ) ^ 3 *
        ponomarenkoDispersion ((ϱ : ℂ) * ponomarenkoSegmentPoint t) :=
  rfl

/-- The scaled dispersion along the segment is a continuous function of `t`. -/
theorem continuous_ponomarenkoSegmentDispersion {ϱ : ℝ} (hϱ : 0 < ϱ) :
    Continuous (ponomarenkoSegmentDispersion ϱ) := by
  rw [continuous_iff_continuousAt]
  intro t
  show ContinuousAt
    (fun s : ℝ ↦ (ϱ : ℂ) ^ 3 *
      ponomarenkoDispersion ((ϱ : ℂ) * ponomarenkoSegmentPoint s)) t
  have hre : 0 < (((ϱ : ℂ) * ponomarenkoSegmentPoint t).re) := by
    rw [ponomarenkoScaledSegmentPoint_re]
    exact hϱ
  have h1 : ContinuousAt (fun s : ℝ ↦ (ϱ : ℂ) * ponomarenkoSegmentPoint s) t :=
    (continuous_const.mul continuous_ponomarenkoSegmentPoint).continuousAt
  have hD : ContinuousAt ponomarenkoDispersion
      ((ϱ : ℂ) * ponomarenkoSegmentPoint t) :=
    (ponomarenkoDispersion_analyticOnNhd _ hre).continuousAt
  have hcomp : ContinuousAt
      (ponomarenkoDispersion ∘
        fun s : ℝ ↦ (ϱ : ℂ) * ponomarenkoSegmentPoint s) t := by
    refine ContinuousAt.comp ?_ h1
    exact hD
  exact continuousAt_const.mul hcomp

/-- `𝒟(κ) = 1/κ³ + O((Re κ)⁻⁵)`: the difference of the expansions
`eq:bessel-product-expansion` for `ν = 0` and `ν = 2`. -/
theorem norm_ponomarenkoDispersion_sub_inv_cube_le {κ : ℂ} (h1 : 32 ≤ κ.re)
    (h2 : ‖κ‖ ≤ 5 / 4 * κ.re) :
    ‖ponomarenkoDispersion κ - (κ ^ 3)⁻¹‖ ≤ 50 / κ.re ^ 5 := by
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    norm_num at h1
  have hdiff : ModifiedBessel.besselProductExpansion 0 κ -
      ModifiedBessel.besselProductExpansion 2 κ = (κ ^ 3)⁻¹ := by
    rw [ModifiedBessel.besselProductExpansion, ModifiedBessel.besselProductExpansion]
    field_simp
    push_cast
    ring
  rw [ponomarenkoDispersion_apply, ← hdiff, sub_sub_sub_comm]
  refine (norm_sub_le_of_le (ModifiedBessel.norm_I0_mul_K0_sub_expansion_le h1 h2)
    (ModifiedBessel.norm_I2_mul_K2_sub_expansion_le h1 h2)).trans (le_of_eq ?_)
  ring

/-- On the segment the argument `κ = ϱ(1+it)` lies in the sector `‖κ‖ ≤ (5/4) Re κ`. -/
theorem norm_ponomarenkoScaledSegmentPoint_le {ϱ : ℝ} (hϱ : 0 < ϱ) {t : ℝ}
    (ht : |t| ≤ 3 / 4) :
    ‖(ϱ : ℂ) * ponomarenkoSegmentPoint t‖ ≤
      5 / 4 * (((ϱ : ℂ) * ponomarenkoSegmentPoint t).re) := by
  rw [ponomarenkoScaledSegmentPoint_re, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hϱ.le, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_ponomarenkoSegmentPoint_le ht) hϱ.le

/-- The display after `eq:dispersion`, with an explicit constant: on the segment
`κ = ϱ(1+it)` with `|t| ≤ 3/4` and `ϱ ≥ 32`,

`‖ϱ³𝒟(ϱ(1+it)) - (1+it)⁻³‖ ≤ 50/ϱ²`. -/
theorem norm_ponomarenkoSegmentDispersion_sub_inv_cube_le
    {ϱ : ℝ} (hϱ : 32 ≤ ϱ) {t : ℝ} (ht : |t| ≤ 3 / 4) :
    ‖ponomarenkoSegmentDispersion ϱ t - (ponomarenkoSegmentPoint t ^ 3)⁻¹‖ ≤
      50 / ϱ ^ 2 := by
  have hϱpos : 0 < ϱ := by linarith
  have hϱ0 : (ϱ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hϱpos.ne'
  have hw0 := ponomarenkoSegmentPoint_ne_zero t
  have h := norm_ponomarenkoDispersion_sub_inv_cube_le
    (κ := (ϱ : ℂ) * ponomarenkoSegmentPoint t)
    (by rwa [ponomarenkoScaledSegmentPoint_re])
    (norm_ponomarenkoScaledSegmentPoint_le hϱpos ht)
  rw [ponomarenkoScaledSegmentPoint_re] at h
  have heq : ponomarenkoSegmentDispersion ϱ t - (ponomarenkoSegmentPoint t ^ 3)⁻¹ =
      (ϱ : ℂ) ^ 3 * (ponomarenkoDispersion ((ϱ : ℂ) * ponomarenkoSegmentPoint t) -
        (((ϱ : ℂ) * ponomarenkoSegmentPoint t) ^ 3)⁻¹) := by
    rw [ponomarenkoSegmentDispersion_apply]
    field_simp
  rw [heq, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hϱpos.le]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
  field_simp

end FastDynamo
