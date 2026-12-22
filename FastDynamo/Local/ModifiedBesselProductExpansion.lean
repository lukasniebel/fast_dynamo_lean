/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Liouville
public import FastDynamo.Local.PonomarenkoSectorOrderOneProduct

/-!
# The expansions of `I_ν(κ)K_ν(κ)` for `ν = 0` and `ν = 2`

The proof of `lem:jump-horizontal-mode` quotes from DLMF, for `κ = ϱ(1+it)`, `t ∈ [1/2, 3/4]`,
`ν ∈ {0, 2}`, the expansion (`eq:bessel-product-expansion`)

`I_ν(κ)K_ν(κ) = 1/(2κ) - (4ν² - 1)/(16κ³) + O(ϱ⁻⁵)`,   uniformly in `t`.

This module proves it with explicit constants, uniformly on the sector `‖κ‖ ≤ (5/4) Re κ`,
`Re κ ≥ 32`, which contains the segment.

Mathlib has no asymptotic expansions of Bessel functions.  Write `p(z) = z I₁(z)K₁(z)`.  The
recurrences and the Wronskian `I₀K₁ + I₁K₀ = 1/z` give the exact identities

* `4p² - 1 = 2pp'' - p'² - 3p²/z²`,
* `4 (zI₀K₀) p = 1 - (p' + p/z)²`,
* `zI₂K₂ = zI₀K₀ + 2p'/z - 2p/z²`,

and the estimate `‖p(z) - 1/2‖ ≤ 3/(Re z)²` of `Local/PonomarenkoSectorOrderOneProduct.lean`
together with Cauchy's estimates bounds `p'` by a multiple of `(Re z)⁻³` and `p''` by a multiple
of `(Re z)⁻⁴`.  The first identity then determines `p` up to `O((Re z)⁻⁴)`, and the other two
give the two products.

## Contents

* `besselProductExpansion ν κ = 1/(2κ) - (4ν² - 1)/(16κ³)`.
* `norm_I0_mul_K0_sub_expansion_le`, `norm_I2_mul_K2_sub_expansion_le`:
  `eq:bessel-product-expansion` for `ν = 0` and `ν = 2`, with the constants `20` and `30`.
* `I0_mul_K0_ne_zero`, `I2_mul_K2_ne_zero`: both products are non-zero, so that the
  denominators in `eq:bessel-solutions` do not vanish.  `I1_mul_K1_ne_zero` is the same
  statement for the order-one product.
-/

@[expose] public section

noncomputable section

namespace FastDynamo
namespace ModifiedBessel

open Complex Metric Set

/-! ## The order-one product and its two derivatives -/

/-- The normalised order-one product `p(z) = z I₁(z)K₁(z)`. -/
def orderOneProduct (z : ℂ) : ℂ :=
  z * ponomarenkoOrderOneProduct z

/-- The first derivative of `p`, in terms of Bessel functions. -/
def orderOneProductDeriv (z : ℂ) : ℂ :=
  z * (I0 z * K1 z - I1 z * K0 z) - I1 z * K1 z

/-- The second derivative of `p`, in terms of Bessel functions. -/
def orderOneProductSecondDeriv (z : ℂ) : ℂ :=
  (I0 z * K1 z - I1 z * K0 z) +
      z * (2 * (I1 z * K1 z) - I0 z * (K0 z + K2 z) / 2 - (I0 z + I2 z) * K0 z / 2) -
    ((I0 z + I2 z) * K1 z / 2 - I1 z * (K0 z + K2 z) / 2)

private theorem ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by
  rintro rfl
  simp at hz

private theorem I1_eq (z : ℂ) : I1 z = z / 2 * (I0 z - I2 z) := I1_eq_half_mul_I0_sub_I2 z

private theorem cross {z : ℂ} (hz : 0 < z.re) :
    z ^ 2 * (I0 z * K2 z - I2 z * K0 z) = 2 := by
  rw [besselCross_eq_two_div_sq hz]
  field_simp [ne_zero_of_re_pos hz]

/-- `p` has derivative `orderOneProductDeriv`. -/
theorem hasDerivAt_orderOneProduct {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt orderOneProduct (orderOneProductDeriv z) z := by
  have h := (hasDerivAt_id z).mul ((I1_hasDerivAt z).mul (hasDerivAt_K1_eq_neg_K0_add_K2 hz))
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, id_eq, orderOneProductDeriv, I1_eq z, K1_eq_z_div_two_mul_K2_sub_K0 hz]
  ring

/-- `orderOneProductDeriv` has derivative `orderOneProductSecondDeriv`. -/
theorem hasDerivAt_orderOneProductDeriv {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt orderOneProductDeriv (orderOneProductSecondDeriv z) z := by
  have hI1 := I1_hasDerivAt z
  have hK1 := hasDerivAt_K1_eq_neg_K0_add_K2 hz
  have h := ((hasDerivAt_id z).mul (((I0_hasDerivAt_I1 z).mul hK1).sub
    (hI1.mul (hasDerivAt_K0_eq_neg_K1 hz)))).sub (hI1.mul hK1)
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply, id_eq, orderOneProductSecondDeriv]
  ring

private theorem orderOneProduct_mul_inv {z : ℂ} (hz : 0 < z.re) :
    orderOneProduct z * z⁻¹ = I1 z * K1 z := by
  rw [orderOneProduct, ponomarenkoOrderOneProduct]
  field_simp [ne_zero_of_re_pos hz]

/-- `4p² - 1 = 2pp'' - p'² - 3p²/z²`. -/
theorem four_mul_orderOneProduct_sq_sub_one {z : ℂ} (hz : 0 < z.re) :
    4 * orderOneProduct z ^ 2 - 1 =
      2 * orderOneProduct z * orderOneProductSecondDeriv z - orderOneProductDeriv z ^ 2 -
        3 * (orderOneProduct z * z⁻¹) ^ 2 := by
  rw [orderOneProduct_mul_inv hz]
  simp only [orderOneProduct, ponomarenkoOrderOneProduct, orderOneProductDeriv,
    orderOneProductSecondDeriv, I1_eq z, K1_eq_z_div_two_mul_K2_sub_K0 hz]
  linear_combination ((z ^ 2 * (I0 z * K2 z - I2 z * K0 z) + 2) / 4) * cross hz

/-- `4 (z I₀K₀) p = 1 - (p' + p/z)²`. -/
theorem four_mul_orderZeroProduct_mul_orderOneProduct {z : ℂ} (hz : 0 < z.re) :
    4 * (z * (I0 z * K0 z)) * orderOneProduct z =
      1 - (orderOneProductDeriv z + orderOneProduct z * z⁻¹) ^ 2 := by
  rw [orderOneProduct_mul_inv hz]
  simp only [orderOneProduct, ponomarenkoOrderOneProduct, orderOneProductDeriv,
    I1_eq z, K1_eq_z_div_two_mul_K2_sub_K0 hz]
  linear_combination ((z ^ 2 * (I0 z * K2 z - I2 z * K0 z) + 2) / 4) * cross hz

/-- `z I₂K₂ = z I₀K₀ + 2p'/z - 2p/z²`. -/
theorem orderTwoProduct_eq {z : ℂ} (hz : 0 < z.re) :
    z * (I2 z * K2 z) = z * (I0 z * K0 z) + 2 * orderOneProductDeriv z * z⁻¹ -
      2 * orderOneProduct z * z⁻¹ ^ 2 := by
  have hz0 := ne_zero_of_re_pos hz
  simp only [orderOneProduct, ponomarenkoOrderOneProduct, orderOneProductDeriv,
    I1_eq z, K1_eq_z_div_two_mul_K2_sub_K0 hz]
  field_simp
  ring

/-! ## Cauchy's estimates -/

/-- The leading estimate `‖p(z) - 1/2‖ ≤ 3/(Re z)²` on the sector of aperture two. -/
private theorem norm_orderOneProduct_sub_half_le {z : ℂ} (h1 : 1 ≤ z.re) (h2 : ‖z‖ ≤ 2 * z.re) :
    ‖orderOneProduct z - 1 / 2‖ ≤ 3 / z.re ^ 2 :=
  norm_ponomarenkoOrderOneProduct_mul_sub_half_le_three_div_re_sq h1 h2

/-- Points of a disc about `z` of radius `r ≤ Re z / 2`. -/
private theorem mem_disc {z w : ℂ} {r : ℝ} (hw : w ∈ closedBall z r) :
    z.re - r ≤ w.re ∧ ‖w‖ ≤ ‖z‖ + r := by
  rw [mem_closedBall, dist_eq_norm] at hw
  have h1 := (Complex.abs_re_le_norm (w - z)).trans hw
  rw [Complex.sub_re] at h1
  have h2 : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa using norm_add_le (w - z) z
  exact ⟨by linarith [(abs_le.1 h1).1], by linarith⟩

/-- Cauchy's estimates for `p'` and `p''` at the centre of a disc on which `p` is close
to `1/2`. -/
private theorem norm_derivs_le {z : ℂ} {r M : ℝ} (hr : 0 < r) (hrz : r < z.re)
    (hM : ∀ w ∈ closedBall z r, ‖orderOneProduct w - 1 / 2‖ ≤ M) :
    ‖orderOneProductDeriv z‖ ≤ M / r ∧ ‖orderOneProductSecondDeriv z‖ ≤ 2 * M / r ^ 2 := by
  have hre : ∀ w ∈ closedBall z r, 0 < w.re := fun w hw => by linarith [(mem_disc hw).1]
  have hz : 0 < z.re := hr.trans hrz
  have hderiv : ∀ w : ℂ, 0 < w.re →
      HasDerivAt (fun u => orderOneProduct u - 1 / 2) (orderOneProductDeriv w) w :=
    fun w hw => (hasDerivAt_orderOneProduct hw).sub_const _
  have hdiff : DiffContOnCl ℂ (fun u => orderOneProduct u - 1 / 2) (ball z r) := by
    have hd : DifferentiableOn ℂ (fun u => orderOneProduct u - 1 / 2) (closedBall z r) :=
      fun w hw => (hderiv w (hre w hw)).differentiableAt.differentiableWithinAt
    exact DiffContOnCl.mk_ball (hd.mono ball_subset_closedBall) hd.continuousOn
  have hsphere : ∀ w ∈ sphere z r, ‖orderOneProduct w - 1 / 2‖ ≤ M :=
    fun w hw => hM w (sphere_subset_closedBall hw)
  constructor
  · have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdiff hsphere
    rwa [(hderiv z hz).deriv] at h
  · have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hr hdiff hsphere
    have h2 : iteratedDeriv 2 (fun u => orderOneProduct u - 1 / 2) z =
        orderOneProductSecondDeriv z := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have heq : deriv (fun u => orderOneProduct u - 1 / 2) =ᶠ[nhds z] orderOneProductDeriv := by
        filter_upwards [(Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hz]
          with w hw
        exact (hderiv w hw).deriv
      rw [heq.deriv_eq]
      exact (hasDerivAt_orderOneProductDeriv hz).deriv
    rw [h2] at h
    simpa using h

/-! ## The algebra of the error terms

In this section `u` stands for `1/Re z` and `ζ` for `1/z`. -/

private theorem norm_sq_le_of_le {a : ℂ} {b : ℝ} (h : ‖a‖ ≤ b) : ‖a ^ 2‖ ≤ b ^ 2 := by
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg a) h 2

/-- First improvement: the crude bounds on a disc of radius `Re z/7` give
`‖p - 1/2‖ ≤ (2/5)/(Re z)²`. -/
private theorem error_step_one {e d₁ d₂ ζ : ℂ} {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1 / 28)
    (h : 4 * (1 / 2 + e) ^ 2 - 1 =
      2 * (1 / 2 + e) * d₂ - d₁ ^ 2 - 3 * ((1 / 2 + e) * ζ) ^ 2)
    (hζ : ‖ζ‖ ≤ u) (he : ‖e‖ ≤ 3 * u ^ 2) (h₁ : ‖d₁‖ ≤ 29 * u ^ 3) (h₂ : ‖d₂‖ ≤ 401 * u ^ 4) :
    ‖e‖ ≤ 2 / 5 * u ^ 2 := by
  have hu2 : u ^ 2 ≤ 1 / 784 := by nlinarith
  have hv : 0 ≤ u ^ 2 := sq_nonneg u
  have hu4 : u ^ 4 ≤ u ^ 2 / 784 := by nlinarith
  have hu6 : u ^ 6 ≤ u ^ 2 / 614656 := by nlinarith [mul_nonneg hv (sq_nonneg (u ^ 2))]
  have hp : ‖1 / 2 + e‖ ≤ 63 / 125 :=
    (norm_add_le_of_le (by norm_num : ‖(1 / 2 : ℂ)‖ ≤ 1 / 2) he).trans (by linarith)
  have key : 4 * e = 2 * (1 / 2 + e) * d₂ - d₁ ^ 2 - 3 * ((1 / 2 + e) * ζ) ^ 2 - 4 * e ^ 2 := by
    linear_combination h
  have hb : ‖4 * e‖ ≤ 2 * (63 / 125) * (401 * u ^ 4) + (29 * u ^ 3) ^ 2 +
      3 * (63 / 125 * u) ^ 2 + 4 * (3 * u ^ 2) ^ 2 := by
    rw [key]
    exact norm_sub_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le
      (norm_mul_le_of_le (norm_mul_le_of_le (by norm_num) hp) h₂) (norm_sq_le_of_le h₁))
      (norm_mul_le_of_le (by norm_num) (norm_sq_le_of_le (norm_mul_le_of_le hp hζ))))
      (norm_mul_le_of_le (by norm_num) (norm_sq_le_of_le he))
  rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num] at hb
  nlinarith

/-- Second improvement: `p = 1/2 - 3/(16z²) + O((Re z)⁻⁴)`. -/
private theorem error_step_two {e d₁ d₂ ζ : ℂ} {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1 / 32)
    (h : 4 * (1 / 2 + e) ^ 2 - 1 =
      2 * (1 / 2 + e) * d₂ - d₁ ^ 2 - 3 * ((1 / 2 + e) * ζ) ^ 2)
    (hζ : ‖ζ‖ ≤ u) (he : ‖e‖ ≤ 2 / 5 * u ^ 2) (h₁ : ‖d₁‖ ≤ 21 / 5 * u ^ 3)
    (h₂ : ‖d₂‖ ≤ 67 * u ^ 4) :
    ‖e + 3 / 16 * ζ ^ 2‖ ≤ 35 / 2 * u ^ 4 := by
  have hu2 : u ^ 2 ≤ 1 / 1024 := by nlinarith
  have hv : 0 ≤ u ^ 2 := sq_nonneg u
  have hu6 : u ^ 6 ≤ u ^ 4 / 1024 := by nlinarith [mul_nonneg hv hv]
  have hp : ‖1 / 2 + e‖ ≤ 501 / 1000 :=
    (norm_add_le_of_le (by norm_num : ‖(1 / 2 : ℂ)‖ ≤ 1 / 2) he).trans (by linarith)
  have hone : ‖1 + e‖ ≤ 1001 / 1000 :=
    (norm_add_le_of_le (by norm_num : ‖(1 : ℂ)‖ ≤ 1) he).trans (by linarith)
  have key : 4 * (e + 3 / 16 * ζ ^ 2) =
      2 * (1 / 2 + e) * d₂ - d₁ ^ 2 - 3 * (ζ ^ 2 * (e * (1 + e))) - 4 * e ^ 2 := by
    linear_combination h
  have hb : ‖4 * (e + 3 / 16 * ζ ^ 2)‖ ≤ 2 * (501 / 1000) * (67 * u ^ 4) +
      (21 / 5 * u ^ 3) ^ 2 + 3 * (u ^ 2 * (2 / 5 * u ^ 2 * (1001 / 1000))) +
        4 * (2 / 5 * u ^ 2) ^ 2 := by
    rw [key]
    exact norm_sub_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le
      (norm_mul_le_of_le (norm_mul_le_of_le (by norm_num) hp) h₂) (norm_sq_le_of_le h₁))
      (norm_mul_le_of_le (by norm_num) (norm_mul_le_of_le (norm_sq_le_of_le hζ)
        (norm_mul_le_of_le he hone))))
      (norm_mul_le_of_le (by norm_num) (norm_sq_le_of_le he))
  rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num] at hb
  nlinarith [mul_nonneg hv hv]

/-- The order-zero product. -/
private theorem error_order_zero {e d₁ ζ p₀ : ℂ} {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1 / 32)
    (h : 4 * p₀ * (1 / 2 + e) = 1 - (d₁ + (1 / 2 + e) * ζ) ^ 2)
    (hζ : ‖ζ‖ ≤ u) (he : ‖e‖ ≤ 2 / 5 * u ^ 2) (h₁ : ‖d₁‖ ≤ 21 / 5 * u ^ 3)
    (hE : ‖e + 3 / 16 * ζ ^ 2‖ ≤ 35 / 2 * u ^ 4) :
    ‖p₀ - (1 / 2 + ζ ^ 2 / 16)‖ ≤ 20 * u ^ 4 := by
  have hu2 : u ^ 2 ≤ 1 / 1024 := by nlinarith
  have hv : 0 ≤ u ^ 2 := sq_nonneg u
  have hu6 : u ^ 6 ≤ u ^ 4 / 1024 := by nlinarith [mul_nonneg hv hv]
  have hδ : ‖d₁ + e * ζ‖ ≤ 23 / 5 * u ^ 3 :=
    (norm_add_le_of_le h₁ (norm_mul_le_of_le he hζ)).trans (by nlinarith)
  have key : 4 * (1 / 2 + e) * (p₀ - (1 / 2 + ζ ^ 2 / 16)) =
      -(2 * (e + 3 / 16 * ζ ^ 2)) - ζ * (d₁ + e * ζ) - (d₁ + e * ζ) ^ 2 -
        1 / 4 * (e * ζ ^ 2) := by
    linear_combination h
  have hb : ‖4 * (1 / 2 + e) * (p₀ - (1 / 2 + ζ ^ 2 / 16))‖ ≤ 2 * (35 / 2 * u ^ 4) +
      u * (23 / 5 * u ^ 3) + (23 / 5 * u ^ 3) ^ 2 + 1 / 4 * (2 / 5 * u ^ 2 * u ^ 2) := by
    rw [key]
    exact norm_sub_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le
      (by rw [norm_neg]; exact norm_mul_le_of_le (by norm_num) hE) (norm_mul_le_of_le hζ hδ))
      (norm_sq_le_of_le hδ))
      (norm_mul_le_of_le (by norm_num) (norm_mul_le_of_le he (norm_sq_le_of_le hζ)))
  have hlow : 499 / 250 ≤ ‖4 * (1 / 2 + e)‖ := by
    have h1 : ‖(2 : ℂ)‖ ≤ ‖4 * (1 / 2 + e)‖ + ‖4 * e‖ := by
      have := norm_sub_le (4 * (1 / 2 + e)) (4 * e)
      rwa [show 4 * (1 / 2 + e) - 4 * e = 2 by ring] at this
    rw [norm_mul (4 : ℂ) e, show ‖(4 : ℂ)‖ = 4 by norm_num,
      show ‖(2 : ℂ)‖ = 2 by norm_num] at h1
    linarith
  rw [norm_mul] at hb
  have hmul := mul_le_mul_of_nonneg_right hlow (norm_nonneg (p₀ - (1 / 2 + ζ ^ 2 / 16)))
  nlinarith [mul_nonneg hv hv]

/-- The order-two product. -/
private theorem error_order_two {e d₁ ζ p₀ p₂ : ℂ} {u : ℝ}
    (h : p₂ = p₀ + 2 * d₁ * ζ - 2 * (1 / 2 + e) * ζ ^ 2)
    (hζ : ‖ζ‖ ≤ u) (he : ‖e‖ ≤ 2 / 5 * u ^ 2) (h₁ : ‖d₁‖ ≤ 21 / 5 * u ^ 3)
    (h₀ : ‖p₀ - (1 / 2 + ζ ^ 2 / 16)‖ ≤ 20 * u ^ 4) :
    ‖p₂ - (1 / 2 - 15 / 16 * ζ ^ 2)‖ ≤ 30 * u ^ 4 := by
  have key : p₂ - (1 / 2 - 15 / 16 * ζ ^ 2) =
      (p₀ - (1 / 2 + ζ ^ 2 / 16)) + 2 * (d₁ * ζ) - 2 * (e * ζ ^ 2) := by
    linear_combination h
  have hb : ‖p₂ - (1 / 2 - 15 / 16 * ζ ^ 2)‖ ≤
      20 * u ^ 4 + 2 * (21 / 5 * u ^ 3 * u) + 2 * (2 / 5 * u ^ 2 * u ^ 2) := by
    rw [key]
    exact norm_sub_le_of_le (norm_add_le_of_le h₀
      (norm_mul_le_of_le (by norm_num) (norm_mul_le_of_le h₁ hζ)))
      (norm_mul_le_of_le (by norm_num) (norm_mul_le_of_le he (norm_sq_le_of_le hζ)))
  nlinarith [mul_nonneg (sq_nonneg u) (sq_nonneg u)]

/-! ## The expansions -/

private theorem norm_inv_le_inv_re {z : ℂ} (hz : 0 < z.re) : ‖z⁻¹‖ ≤ z.re⁻¹ := by
  rw [norm_inv]
  exact inv_anti₀ hz (Complex.re_le_norm z)

/-- `‖p(z) - 1/2‖ ≤ (2/5)/(Re z)²` for `Re z ≥ 28`, `‖z‖ ≤ (11/7) Re z`. -/
private theorem norm_orderOneProduct_sub_half_le_improved {z : ℂ} (h1 : 28 ≤ z.re)
    (h2 : ‖z‖ ≤ 11 / 7 * z.re) :
    ‖orderOneProduct z - 1 / 2‖ ≤ 2 / 5 * z.re⁻¹ ^ 2 := by
  have hz : 0 < z.re := by linarith
  obtain ⟨hd1, hd2⟩ := norm_derivs_le (z := z) (r := z.re / 7) (M := 49 / 12 * z.re⁻¹ ^ 2)
    (by positivity) (by linarith) (fun w hw => by
      obtain ⟨h3, h4⟩ := mem_disc hw
      have hw' : 0 < w.re := by linarith
      refine (norm_orderOneProduct_sub_half_le (by linarith) (by linarith)).trans ?_
      rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith)
  have he : ‖orderOneProduct z - 1 / 2‖ ≤ 3 * z.re⁻¹ ^ 2 := by
    refine (norm_orderOneProduct_sub_half_le (by linarith) (by linarith)).trans (le_of_eq ?_)
    rw [inv_pow, div_eq_mul_inv]
  refine error_step_one (d₁ := orderOneProductDeriv z) (d₂ := orderOneProductSecondDeriv z)
    (ζ := z⁻¹) (by positivity) ?_ ?_ (norm_inv_le_inv_re hz) he ?_ ?_
  · rw [one_div]
    exact inv_anti₀ (by norm_num) h1
  · simpa using four_mul_orderOneProduct_sq_sub_one hz
  · refine hd1.trans ?_
    have : 49 / 12 * z.re⁻¹ ^ 2 / (z.re / 7) = 343 / 12 * z.re⁻¹ ^ 3 := by
      field_simp
      norm_num
    rw [this]
    gcongr
    norm_num
  · refine hd2.trans ?_
    have : 2 * (49 / 12 * z.re⁻¹ ^ 2) / (z.re / 7) ^ 2 = 2401 / 6 * z.re⁻¹ ^ 4 := by
      field_simp
      norm_num
    rw [this]
    gcongr
    norm_num

/-- The two products on the sector, after multiplication by `z`. -/
private theorem norm_mul_products_sub_le {z : ℂ} (h1 : 32 ≤ z.re) (h2 : ‖z‖ ≤ 5 / 4 * z.re) :
    ‖z * (I0 z * K0 z) - (1 / 2 + z⁻¹ ^ 2 / 16)‖ ≤ 20 * z.re⁻¹ ^ 4 ∧
      ‖z * (I2 z * K2 z) - (1 / 2 - 15 / 16 * z⁻¹ ^ 2)‖ ≤ 30 * z.re⁻¹ ^ 4 := by
  have hz : 0 < z.re := by linarith
  have hζ := norm_inv_le_inv_re hz
  have hu : 0 ≤ z.re⁻¹ := by positivity
  have hu' : z.re⁻¹ ≤ 1 / 32 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h1
  obtain ⟨hd1, hd2⟩ := norm_derivs_le (z := z) (r := z.re / 8) (M := 128 / 245 * z.re⁻¹ ^ 2)
    (by positivity) (by linarith) (fun w hw => by
      obtain ⟨h3, h4⟩ := mem_disc hw
      have hw' : 0 < w.re := by linarith
      refine (norm_orderOneProduct_sub_half_le_improved (by linarith) (by linarith)).trans ?_
      have h5 : w.re⁻¹ ≤ 8 / 7 * z.re⁻¹ := by
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hw' hz]
        linarith
      have h6 : w.re⁻¹ ^ 2 ≤ (8 / 7 * z.re⁻¹) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h5 2
      nlinarith)
  have he := norm_orderOneProduct_sub_half_le_improved (z := z) (by linarith) (by linarith)
  have h₁ : ‖orderOneProductDeriv z‖ ≤ 21 / 5 * z.re⁻¹ ^ 3 := by
    refine hd1.trans ?_
    have : 128 / 245 * z.re⁻¹ ^ 2 / (z.re / 8) = 1024 / 245 * z.re⁻¹ ^ 3 := by
      field_simp
      norm_num
    rw [this]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have h₂ : ‖orderOneProductSecondDeriv z‖ ≤ 67 * z.re⁻¹ ^ 4 := by
    refine hd2.trans ?_
    have : 2 * (128 / 245 * z.re⁻¹ ^ 2) / (z.re / 8) ^ 2 = 16384 / 245 * z.re⁻¹ ^ 4 := by
      field_simp
      norm_num
    rw [this]
    gcongr
    norm_num
  have hE := error_step_two (ζ := z⁻¹) hu hu'
    (by simpa using four_mul_orderOneProduct_sq_sub_one hz) hζ he h₁ h₂
  have h₀ := error_order_zero (p₀ := z * (I0 z * K0 z)) hu hu'
    (by simpa using four_mul_orderZeroProduct_mul_orderOneProduct hz) hζ he h₁ hE
  exact ⟨h₀, error_order_two (by simpa using orderTwoProduct_eq hz) hζ he h₁ h₀⟩

/-- The two leading terms `1/(2κ) - (4ν² - 1)/(16κ³)` of `I_ν(κ)K_ν(κ)` in
`eq:bessel-product-expansion`. -/
def besselProductExpansion (ν : ℕ) (κ : ℂ) : ℂ :=
  1 / (2 * κ) - (4 * (ν : ℂ) ^ 2 - 1) / (16 * κ ^ 3)

/-- Division by `z` in the previous estimates. -/
private theorem norm_sub_le_of_mul {z a b : ℂ} {C : ℝ} (hz : 0 < z.re)
    (h : ‖z * a - b‖ ≤ C * z.re⁻¹ ^ 4) : ‖a - b * z⁻¹‖ ≤ C / z.re ^ 5 := by
  have hz0 := ne_zero_of_re_pos hz
  have h1 : a - b * z⁻¹ = (z * a - b) * z⁻¹ := by
    field_simp
  rw [h1]
  refine (norm_mul_le_of_le h (norm_inv_le_inv_re hz)).trans (le_of_eq ?_)
  field_simp

/-- **`eq:bessel-product-expansion` for `ν = 0`**, with an explicit constant. -/
theorem norm_I0_mul_K0_sub_expansion_le {κ : ℂ} (h1 : 32 ≤ κ.re) (h2 : ‖κ‖ ≤ 5 / 4 * κ.re) :
    ‖I0 κ * K0 κ - besselProductExpansion 0 κ‖ ≤ 20 / κ.re ^ 5 := by
  have hκ : 0 < κ.re := by linarith
  have hκ0 := ne_zero_of_re_pos hκ
  have h := norm_sub_le_of_mul hκ (norm_mul_products_sub_le h1 h2).1
  have heq : (1 / 2 + κ⁻¹ ^ 2 / 16) * κ⁻¹ = besselProductExpansion 0 κ := by
    rw [besselProductExpansion]
    field_simp
    push_cast
    ring
  rwa [heq] at h

/-- **`eq:bessel-product-expansion` for `ν = 2`**, with an explicit constant. -/
theorem norm_I2_mul_K2_sub_expansion_le {κ : ℂ} (h1 : 32 ≤ κ.re) (h2 : ‖κ‖ ≤ 5 / 4 * κ.re) :
    ‖I2 κ * K2 κ - besselProductExpansion 2 κ‖ ≤ 30 / κ.re ^ 5 := by
  have hκ : 0 < κ.re := by linarith
  have hκ0 := ne_zero_of_re_pos hκ
  have h := norm_sub_le_of_mul hκ (norm_mul_products_sub_le h1 h2).2
  have heq : (1 / 2 - 15 / 16 * κ⁻¹ ^ 2) * κ⁻¹ = besselProductExpansion 2 κ := by
    rw [besselProductExpansion]
    field_simp
    push_cast
    ring
  rwa [heq] at h

/-! ## The products do not vanish -/

/-- The leading terms dominate: a product with an error of at most `30/(Re κ)⁵` is non-zero. -/
private theorem ne_zero_of_norm_sub_expansion_le {κ a : ℂ} {ν : ℕ} (hν : ν ≤ 2)
    (h1 : 32 ≤ κ.re) (h2 : ‖κ‖ ≤ 5 / 4 * κ.re)
    (h : ‖a - besselProductExpansion ν κ‖ ≤ 30 / κ.re ^ 5) : a ≠ 0 := by
  rintro rfl
  have hκ : 0 < κ.re := by linarith
  have hκ0 := ne_zero_of_re_pos hκ
  have hu' : κ.re⁻¹ ≤ 1 / 32 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h1
  have hu : 0 ≤ κ.re⁻¹ := by positivity
  rw [zero_sub, norm_neg] at h
  have hc : ‖(4 * (ν : ℂ) ^ 2 - 1) / 16‖ ≤ 1 := by
    interval_cases ν <;> norm_num
  have heq : κ * besselProductExpansion ν κ + (4 * (ν : ℂ) ^ 2 - 1) / 16 * κ⁻¹ ^ 2 =
      1 / 2 := by
    rw [besselProductExpansion]
    field_simp
    ring
  have hb := norm_add_le_of_le (norm_mul_le_of_le h2 h)
    (norm_mul_le_of_le hc (norm_sq_le_of_le (norm_inv_le_inv_re hκ)))
  rw [heq] at hb
  have hsimp : 5 / 4 * κ.re * (30 / κ.re ^ 5) = 75 / 2 * κ.re⁻¹ ^ 4 := by
    field_simp
    norm_num
  have hu2 : κ.re⁻¹ ^ 2 ≤ (1 / 32) ^ 2 := pow_le_pow_left₀ hu hu' 2
  have hu4 : κ.re⁻¹ ^ 4 ≤ (1 / 32) ^ 4 := pow_le_pow_left₀ hu hu' 4
  rw [hsimp, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at hb
  linarith

/-- `I₀(κ)K₀(κ) ≠ 0`: the denominators of `B₋` in `eq:bessel-solutions` do not vanish. -/
theorem I0_mul_K0_ne_zero {κ : ℂ} (h1 : 32 ≤ κ.re) (h2 : ‖κ‖ ≤ 5 / 4 * κ.re) :
    I0 κ * K0 κ ≠ 0 :=
  ne_zero_of_norm_sub_expansion_le (ν := 0) (by norm_num) h1 h2
    ((norm_I0_mul_K0_sub_expansion_le h1 h2).trans (by gcongr; norm_num))

/-- `I₂(κ)K₂(κ) ≠ 0`: the denominators of `B₊` in `eq:bessel-solutions` do not vanish. -/
theorem I2_mul_K2_ne_zero {κ : ℂ} (h1 : 32 ≤ κ.re) (h2 : ‖κ‖ ≤ 5 / 4 * κ.re) :
    I2 κ * K2 κ ≠ 0 :=
  ne_zero_of_norm_sub_expansion_le (ν := 2) le_rfl h1 h2 (norm_I2_mul_K2_sub_expansion_le h1 h2)

/-- `I₁(κ)K₁(κ) ≠ 0`, from `‖κI₁(κ)K₁(κ) - 1/2‖ ≤ (2/5)/(Re κ)²`. -/
theorem I1_mul_K1_ne_zero {κ : ℂ} (h1 : 32 ≤ κ.re) (h2 : ‖κ‖ ≤ 5 / 4 * κ.re) :
    I1 κ * K1 κ ≠ 0 := by
  intro hzero
  have h := norm_orderOneProduct_sub_half_le_improved (z := κ) (by linarith) (by linarith)
  rw [orderOneProduct, ponomarenkoOrderOneProduct, hzero, mul_zero, zero_sub, norm_neg,
    show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at h
  have hu' : κ.re⁻¹ ≤ 1 / 32 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h1
  have hu : 0 ≤ κ.re⁻¹ := inv_nonneg.2 (by linarith)
  have hu2 : κ.re⁻¹ ^ 2 ≤ (1 / 32) ^ 2 := pow_le_pow_left₀ hu hu' 2
  linarith

end ModifiedBessel
end FastDynamo
