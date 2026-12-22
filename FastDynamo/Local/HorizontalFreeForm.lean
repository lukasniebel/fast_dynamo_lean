/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Local.HorizontalWeakForm
public import FastDynamo.Analysis.WholePlaneH1AntiDual
public import FastDynamo.Analysis.WholePlaneH1Translation

/-!
# The free operator `F_z : V → V*` and its inverse Fourier multiplier

§2.3 of the paper sets `V = H¹(ℝ²;ℂ²)`, `F_z = z - (Δ_⊥ - 4π²)`, and uses that *"the Fourier
multiplier `(z + |ξ|² + 4π²)⁻¹` shows that `F_z` is an isomorphism from `V` to `V*` for
`re z > 0`"*.  This module carries out that argument, with a free axial wavenumber `N` in place
of `2π`.

The Fourier side of `V` is the bijection `h1CoeffToGraph : L² → V`, which sends `c` to the field
with transform `⟨ξ⟩⁻¹ c`, `⟨ξ⟩ = (1 + |ξ|²)^{1/2}`; the Fourier side of `V*` is
`wholePlaneH1AntiDualCoeff : V* → L²`, which sends `u` to `⟨ξ⟩⁻¹ û`.  In Mathlib's normalisation
of the Fourier transform the symbol of `F_z` is

`a_z(ξ) = z + |2πξ|² + N²`   (`freeHorizontalSymbol`),

so that `F_z` becomes multiplication by `⟨ξ⟩⁻² a_z(ξ)` on `L²` (`freeHorizontalForm_coeff`).  This
function is bounded, and for `re z > 0` it is bounded away from zero because
`|a_z(ξ)| ≥ min(1, re z) ⟨ξ⟩²`; the inverse is multiplication by `⟨ξ⟩² a_z(ξ)⁻¹`.

## Contents

* `freeHorizontalForm`: the form `F_z`.
* `freeHorizontalFormInverse`: the multiplier `a_z(ξ)⁻¹` as a bounded operator `V* → V`;
  `fourier_freeHorizontalFormInverse` is the formula `𝓕(F_z⁻¹u)(ξ) = a_z(ξ)⁻¹ û(ξ)`.
* `freeHorizontalFormEquiv`, `freeHorizontalForm_bijective`: `F_z : V → V*` is an isomorphism
  for `re z > 0`.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace HorizontalWeakForm

/-! ## The form `F_z` -/

/-- The free horizontal form `F_z = z - (Δ_⊥ - N²)` of §2.3 of the paper, written weakly on
`H¹(ℝ²;ℂ²)`. -/
def freeHorizontalForm (N : ℝ) (z : ℂ) : ComplexForm WholePlaneC2H1 :=
  horizontalDirichletForm + ((N : ℂ) ^ 2 + z) • horizontalMassForm

/-- Evaluation of the free form. -/
theorem freeHorizontalForm_apply (N : ℝ) (z : ℂ) (b phi : WholePlaneC2H1) :
    freeHorizontalForm N z b phi =
      (∑ j : Fin 2, inner ℂ (wholePlaneH1FirstDerivative C2 j phi)
          (wholePlaneH1FirstDerivative C2 j b)) +
        ((N : ℂ) ^ 2 + z) *
          inner ℂ (wholePlaneH1Embedding C2 phi) (wholePlaneH1Embedding C2 b) := by
  simp [freeHorizontalForm, horizontalDirichletForm_apply]

/-! ## The symbol -/

/-- The symbol `a_z(ξ) = z + |2πξ|² + N²` of `F_z`. -/
def freeHorizontalSymbol (N : ℝ) (z : ℂ) (xi : WholePlane) : ℂ :=
  z + ((‖wholePlaneMomentum xi‖ ^ 2 + N ^ 2 : ℝ) : ℂ)

/-- `|2πξ|² = 4π²|ξ|²`. -/
private theorem norm_wholePlaneMomentum_sq (xi : WholePlane) :
    ‖wholePlaneMomentum xi‖ ^ 2 = 4 * Real.pi ^ 2 * ‖xi‖ ^ 2 := by
  rw [wholePlaneMomentum, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The symbol dominates the weight of `H¹`:
`min(1, re z)(1 + |ξ|²) ≤ |a_z(ξ)|`. -/
theorem le_norm_freeHorizontalSymbol (N : ℝ) (z : ℂ) (xi : WholePlane) :
    min 1 z.re * (1 + ‖xi‖ ^ 2) ≤ ‖freeHorizontalSymbol N z xi‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  have hpi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  have h0 : 0 ≤ ‖xi‖ ^ 2 := sq_nonneg _
  have h1 : min 1 z.re * ‖xi‖ ^ 2 ≤ 1 * ‖xi‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) h0
  have h2 : 1 * ‖xi‖ ^ 2 ≤ 4 * Real.pi ^ 2 * ‖xi‖ ^ 2 := mul_le_mul_of_nonneg_right hpi h0
  have h3 : min 1 z.re ≤ z.re := min_le_right _ _
  rw [freeHorizontalSymbol, Complex.add_re, Complex.ofReal_re, norm_wholePlaneMomentum_sq]
  nlinarith [sq_nonneg N]

/-- The symbol has no zero for `re z > 0`. -/
theorem freeHorizontalSymbol_ne_zero (N : ℝ) {z : ℂ} (hz : 0 < z.re) (xi : WholePlane) :
    freeHorizontalSymbol N z xi ≠ 0 := by
  have h := le_norm_freeHorizontalSymbol N z xi
  have h1 : 0 < min 1 z.re * (1 + ‖xi‖ ^ 2) := mul_pos (lt_min one_pos hz) (by positivity)
  exact norm_pos_iff.1 (h1.trans_le h)

/-- The symbol is continuous in the frequency. -/
theorem continuous_freeHorizontalSymbol (N : ℝ) (z : ℂ) :
    Continuous (freeHorizontalSymbol N z) := by
  unfold freeHorizontalSymbol wholePlaneMomentum
  fun_prop

/-- The multiplier `⟨ξ⟩⁻² a_z(ξ)` through which `F_z` acts on Bessel coefficients. -/
def freeHorizontalMultiplier (N : ℝ) (z : ℂ) (xi : WholePlane) : ℂ :=
  freeHorizontalSymbol N z xi / ((1 + ‖xi‖ ^ 2 : ℝ) : ℂ)

/-- The multiplier `⟨ξ⟩² a_z(ξ)⁻¹` through which `F_z⁻¹` acts on Bessel coefficients. -/
def freeHorizontalInverseMultiplier (N : ℝ) (z : ℂ) (xi : WholePlane) : ℂ :=
  ((1 + ‖xi‖ ^ 2 : ℝ) : ℂ) * (freeHorizontalSymbol N z xi)⁻¹

private theorem one_add_norm_sq_ne_zero (xi : WholePlane) :
    ((1 + ‖xi‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (by positivity)

/-- `⟨ξ⟩⁻² a_z(ξ)` is bounded. -/
theorem norm_freeHorizontalMultiplier_le (N : ℝ) (z : ℂ) (xi : WholePlane) :
    ‖freeHorizontalMultiplier N z xi‖ ≤ ‖z‖ + 4 * Real.pi ^ 2 + N ^ 2 := by
  have hpos : 0 < 1 + ‖xi‖ ^ 2 := by positivity
  rw [freeHorizontalMultiplier, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    div_le_iff₀ hpos, freeHorizontalSymbol, norm_wholePlaneMomentum_sq]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  nlinarith [mul_nonneg (norm_nonneg z) (sq_nonneg ‖xi‖), sq_nonneg Real.pi,
    mul_nonneg (sq_nonneg N) (sq_nonneg ‖xi‖)]

/-- `⟨ξ⟩² a_z(ξ)⁻¹` is bounded for `re z > 0`. -/
theorem norm_freeHorizontalInverseMultiplier_le (N : ℝ) {z : ℂ} (hz : 0 < z.re)
    (xi : WholePlane) :
    ‖freeHorizontalInverseMultiplier N z xi‖ ≤ (min 1 z.re)⁻¹ := by
  have hpos : 0 < 1 + ‖xi‖ ^ 2 := by positivity
  have hc : 0 < min 1 z.re := lt_min one_pos hz
  have hs : 0 < ‖freeHorizontalSymbol N z xi‖ :=
    norm_pos_iff.2 (freeHorizontalSymbol_ne_zero N hz xi)
  rw [freeHorizontalInverseMultiplier, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hpos.le, ← div_eq_mul_inv, div_le_iff₀ hs, ← div_eq_inv_mul,
    le_div_iff₀ hc, mul_comm]
  exact le_norm_freeHorizontalSymbol N z xi

/-- The two multipliers are inverse to each other. -/
theorem freeHorizontalMultiplier_mul_inverse (N : ℝ) {z : ℂ} (hz : 0 < z.re)
    (xi : WholePlane) :
    freeHorizontalMultiplier N z xi * freeHorizontalInverseMultiplier N z xi = 1 := by
  have h1 := freeHorizontalSymbol_ne_zero N hz xi
  have h2 := one_add_norm_sq_ne_zero xi
  rw [freeHorizontalMultiplier, freeHorizontalInverseMultiplier]
  field_simp

/-- The `L∞` class of `⟨ξ⟩⁻² a_z(ξ)`. -/
def freeHorizontalMultiplierLInf (N : ℝ) (z : ℂ) : Lp ℂ ∞ (volume : Measure WholePlane) :=
  (memLp_top_of_bound (μ := (volume : Measure WholePlane))
    (((continuous_freeHorizontalSymbol N z).div (by fun_prop)
      fun _ => Complex.ofReal_ne_zero.2 (by positivity)).aestronglyMeasurable)
    (‖z‖ + 4 * Real.pi ^ 2 + N ^ 2)
    (ae_of_all _ (norm_freeHorizontalMultiplier_le N z))).toLp (freeHorizontalMultiplier N z)

/-- The `L∞` class of `⟨ξ⟩² a_z(ξ)⁻¹`, for `re z > 0`. -/
def freeHorizontalInverseMultiplierLInf (N : ℝ) {z : ℂ} (hz : 0 < z.re) :
    Lp ℂ ∞ (volume : Measure WholePlane) :=
  (memLp_top_of_bound (μ := (volume : Measure WholePlane))
    ((Continuous.mul (by fun_prop) ((continuous_freeHorizontalSymbol N z).inv₀
      (freeHorizontalSymbol_ne_zero N hz))).aestronglyMeasurable)
    (min 1 z.re)⁻¹
    (ae_of_all _ (norm_freeHorizontalInverseMultiplier_le N hz))).toLp
      (freeHorizontalInverseMultiplier N z)

theorem freeHorizontalMultiplierLInf_coe_ae (N : ℝ) (z : ℂ) :
    (freeHorizontalMultiplierLInf N z : WholePlane → ℂ) =ᵐ[volume]
      freeHorizontalMultiplier N z :=
  MemLp.coeFn_toLp _

theorem freeHorizontalInverseMultiplierLInf_coe_ae (N : ℝ) {z : ℂ} (hz : 0 < z.re) :
    (freeHorizontalInverseMultiplierLInf N hz : WholePlane → ℂ) =ᵐ[volume]
      freeHorizontalInverseMultiplier N z :=
  MemLp.coeFn_toLp _

/-! ## `F_z` is multiplication by its symbol -/

/-- The recovery weights add up to the multiplier of `F_z`:
`∑_j |2πξ_j|²⟨ξ⟩⁻² + (N² + z)⟨ξ⟩⁻² = ⟨ξ⟩⁻² a_z(ξ)`. -/
private theorem recovery_symbols_sum (N : ℝ) (z : ℂ) (xi : WholePlane) :
    (starRingEnd ℂ (h1CoeffDerivSymbol 0 xi) * h1CoeffDerivSymbol 0 xi +
        starRingEnd ℂ (h1CoeffDerivSymbol 1 xi) * h1CoeffDerivSymbol 1 xi) +
      ((N : ℂ) ^ 2 + z) * (starRingEnd ℂ (h1RecoverMass xi) * h1RecoverMass xi) =
      freeHorizontalMultiplier N z xi := by
  have hm : h1RecoverMass xi * h1RecoverMass xi = (((1 + ‖xi‖ ^ 2 : ℝ)) : ℂ)⁻¹ := by
    rw [h1RecoverMass, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by positivity), Complex.ofReal_inv]
  have hn : (‖xi‖ : ℂ) ^ 2 = (xi 0 : ℂ) ^ 2 + (xi 1 : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    push_cast
    ring
  have hcm : starRingEnd ℂ (h1RecoverMass xi) = h1RecoverMass xi := by
    rw [h1RecoverMass, Complex.conj_ofReal]
  have hcd : ∀ j : Fin 2, starRingEnd ℂ (h1CoeffDerivSymbol j xi) * h1CoeffDerivSymbol j xi =
      4 * (Real.pi : ℂ) ^ 2 * (xi j : ℂ) ^ 2 * (h1RecoverMass xi * h1RecoverMass xi) := by
    intro j
    simp only [h1CoeffDerivSymbol, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, hcm]
    linear_combination (-4 * (Real.pi : ℂ) ^ 2 * (xi j : ℂ) ^ 2 *
      (h1RecoverMass xi * h1RecoverMass xi)) * Complex.I_sq
  rw [hcd 0, hcd 1, hcm, hm, freeHorizontalMultiplier, freeHorizontalSymbol,
    norm_wholePlaneMomentum_sq, div_eq_mul_inv]
  push_cast
  rw [hn]
  ring

/-- The pairing of two fields multiplied by the same bounded function `s`:
`⟨s c, s d⟩ = ∫ |s|² ⟨c, d⟩`. -/
private theorem inner_mul_mul (s : Lp ℂ ∞ (volume : Measure WholePlane))
    (c d : WholePlaneC2L2) :
    Integrable (fun xi => starRingEnd ℂ (s xi) * s xi * inner ℂ (d xi) (c xi)) volume ∧
      inner ℂ (scalarVectorMulL2 (E := C2) volume s d) (scalarVectorMulL2 (E := C2) volume s c) =
        ∫ xi, starRingEnd ℂ (s xi) * s xi * inner ℂ (d xi) (c xi) ∂volume := by
  have hae : (fun xi => inner ℂ
        ((scalarVectorMulL2 (E := C2) volume s d : WholePlane → C2) xi)
        ((scalarVectorMulL2 (E := C2) volume s c : WholePlane → C2) xi)) =ᵐ[volume]
      fun xi => starRingEnd ℂ (s xi) * s xi * inner ℂ (d xi) (c xi) := by
    filter_upwards [scalarVectorMulL2_coe_ae (E := C2) volume s c,
      scalarVectorMulL2_coe_ae (E := C2) volume s d] with xi hc hd
    rw [hc, hd, inner_smul_left, inner_smul_right, mul_assoc]
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) (scalarVectorMulL2 (E := C2) volume s d)
      (scalarVectorMulL2 (E := C2) volume s c)).congr hae, ?_⟩
  rw [L2.inner_def]
  exact integral_congr_ae hae

/-- The derivative part of the form, on the Fourier side. -/
private theorem inner_h1CoeffToDerivL2 (j : Fin 2) (c d : WholePlaneC2L2) :
    inner ℂ (h1CoeffToDerivL2 C2 j d) (h1CoeffToDerivL2 C2 j c) =
      ∫ xi, starRingEnd ℂ (h1CoeffDerivSymbolLInf j xi) * h1CoeffDerivSymbolLInf j xi *
        inner ℂ (d xi) (c xi) ∂volume := by
  rw [← (inner_mul_mul (h1CoeffDerivSymbolLInf j) c d).2, ← h1CoeffToDerivL2_fourier,
    ← h1CoeffToDerivL2_fourier, inner_wholePlaneFourierAnalysis C2]

/-- The zeroth-order part of the form, on the Fourier side. -/
private theorem inner_h1CoeffToValueL2 (c d : WholePlaneC2L2) :
    inner ℂ (h1CoeffToValueL2 C2 d) (h1CoeffToValueL2 C2 c) =
      ∫ xi, starRingEnd ℂ (h1RecoverMassLInf xi) * h1RecoverMassLInf xi *
        inner ℂ (d xi) (c xi) ∂volume := by
  rw [← (inner_mul_mul h1RecoverMassLInf c d).2, ← h1CoeffToValueL2_fourier,
    ← h1CoeffToValueL2_fourier, inner_wholePlaneFourierAnalysis C2]

/-- The free form on the fields with Bessel coefficients `c` and `d`. -/
private theorem freeHorizontalForm_h1CoeffToGraph (N : ℝ) (z : ℂ) (c d : WholePlaneC2L2) :
    freeHorizontalForm N z (h1CoeffToGraph C2 c) (h1CoeffToGraph C2 d) =
      inner ℂ (h1CoeffToDerivL2 C2 0 d) (h1CoeffToDerivL2 C2 0 c) +
          inner ℂ (h1CoeffToDerivL2 C2 1 d) (h1CoeffToDerivL2 C2 1 c) +
        ((N : ℂ) ^ 2 + z) * inner ℂ (h1CoeffToValueL2 C2 d) (h1CoeffToValueL2 C2 c) := by
  rw [freeHorizontalForm_apply, Fin.sum_univ_two]
  simp only [wholePlaneH1FirstDerivative_h1CoeffToGraph, wholePlaneH1Embedding_h1CoeffToGraph]

/-- **`F_z` on the Fourier side.**  On the fields with Bessel coefficients `c` and `d` the form
is `F_z(b, φ) = ⟨⟨ξ⟩⁻² a_z(ξ) c, d⟩`. -/
theorem freeHorizontalForm_coeff (N : ℝ) (z : ℂ) (c d : WholePlaneC2L2) :
    freeHorizontalForm N z (h1CoeffToGraph C2 c) (h1CoeffToGraph C2 d) =
      inner ℂ d (scalarVectorMulL2 (E := C2) volume (freeHorizontalMultiplierLInf N z) c) := by
  have hi0 := (inner_mul_mul (h1CoeffDerivSymbolLInf 0) c d).1
  have hi1 := (inner_mul_mul (h1CoeffDerivSymbolLInf 1) c d).1
  have him := (inner_mul_mul h1RecoverMassLInf c d).1
  rw [freeHorizontalForm_h1CoeffToGraph, inner_h1CoeffToDerivL2, inner_h1CoeffToDerivL2,
    inner_h1CoeffToValueL2, ← integral_const_mul, ← integral_add hi0 hi1]
  refine (integral_add (hi0.add hi1) (him.const_mul ((N : ℂ) ^ 2 + z))).symm.trans ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h1CoeffDerivSymbolLInf_coe_ae 0, h1CoeffDerivSymbolLInf_coe_ae 1,
    h1RecoverMassLInf_coe_ae, freeHorizontalMultiplierLInf_coe_ae N z,
    scalarVectorMulL2_coe_ae (E := C2) volume (freeHorizontalMultiplierLInf N z) c]
    with xi h0 h1 hm ha hc
  rw [Pi.add_apply, hc, ha, inner_smul_right, ← recovery_symbols_sum N z xi, h0, h1, hm]
  ring

/-! ## The inverse multiplier -/

/-- The coefficient of a functional on `V` represents it on Bessel coefficients. -/
private theorem antiDual_apply_h1CoeffToGraph (u : ComplexAntiDual WholePlaneC2H1)
    (d : WholePlaneC2L2) :
    u (h1CoeffToGraph C2 d) = inner ℂ d (wholePlaneH1AntiDualCoeff C2 u) := by
  rw [wholePlaneH1AntiDualToSobolevMinusOne_pair]
  exact congrArg (inner ℂ d) ((wholePlaneSobolevCoeff (-1) C2).apply_symm_apply _)

/-- **The Fourier multiplier `(z + |2πξ|² + N²)⁻¹` as a bounded operator `V* → V`.**  On Bessel
coefficients it is multiplication by `⟨ξ⟩² a_z(ξ)⁻¹`. -/
def freeHorizontalFormInverse (N : ℝ) {z : ℂ} (hz : 0 < z.re) :
    ComplexAntiDual WholePlaneC2H1 →L[ℂ] WholePlaneC2H1 :=
  (h1CoeffToGraph C2).comp
    ((scalarVectorMulL2 (E := C2) volume (freeHorizontalInverseMultiplierLInf N hz)).comp
      (wholePlaneH1AntiDualCoeff C2))

/-- `𝓕(F_z⁻¹u)(ξ) = (z + |2πξ|² + N²)⁻¹ û(ξ)`, where `û = ⟨ξ⟩ c` for the Bessel coefficient
`c = wholePlaneH1AntiDualCoeff u` of `u ∈ V* = H⁻¹`. -/
theorem fourier_freeHorizontalFormInverse (N : ℝ) {z : ℂ} (hz : 0 < z.re)
    (u : ComplexAntiDual WholePlaneC2H1) :
    (wholePlaneFourierAnalysis C2
        (wholePlaneH1Embedding C2 (freeHorizontalFormInverse N hz u)) : WholePlane → C2)
      =ᵐ[volume] fun xi => (freeHorizontalSymbol N z xi)⁻¹ •
        (((Real.sqrt (1 + ‖xi‖ ^ 2) : ℝ) : ℂ) •
          (wholePlaneH1AntiDualCoeff C2 u : WholePlane → C2) xi) := by
  have h : wholePlaneFourierAnalysis C2
      (wholePlaneH1Embedding C2 (freeHorizontalFormInverse N hz u)) =
      scalarVectorMulL2 (E := C2) volume h1RecoverMassLInf
        (scalarVectorMulL2 (E := C2) volume (freeHorizontalInverseMultiplierLInf N hz)
          (wholePlaneH1AntiDualCoeff C2 u)) :=
    h1CoeffToValueL2_fourier C2 _
  rw [h]
  filter_upwards [scalarVectorMulL2_coe_ae (E := C2) volume h1RecoverMassLInf
      (scalarVectorMulL2 (E := C2) volume (freeHorizontalInverseMultiplierLInf N hz)
        (wholePlaneH1AntiDualCoeff C2 u)),
    scalarVectorMulL2_coe_ae (E := C2) volume (freeHorizontalInverseMultiplierLInf N hz)
      (wholePlaneH1AntiDualCoeff C2 u),
    h1RecoverMassLInf_coe_ae, freeHorizontalInverseMultiplierLInf_coe_ae N hz]
    with xi h1 h2 h3 h4
  rw [h1, h2, h3, h4, smul_smul, smul_smul]
  congr 1
  have hs : ((Real.sqrt (1 + ‖xi‖ ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have hsq : ((1 + ‖xi‖ ^ 2 : ℝ) : ℂ) =
      ((Real.sqrt (1 + ‖xi‖ ^ 2) : ℝ) : ℂ) * ((Real.sqrt (1 + ‖xi‖ ^ 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  rw [h1RecoverMass, freeHorizontalInverseMultiplier, hsq, Complex.ofReal_inv]
  field_simp

/-- Multiplication by `⟨ξ⟩⁻² a_z(ξ)` undoes multiplication by `⟨ξ⟩² a_z(ξ)⁻¹`. -/
private theorem multiplier_inverseMultiplier (N : ℝ) {z : ℂ} (hz : 0 < z.re)
    (c : WholePlaneC2L2) :
    scalarVectorMulL2 (E := C2) volume (freeHorizontalMultiplierLInf N z)
      (scalarVectorMulL2 (E := C2) volume (freeHorizontalInverseMultiplierLInf N hz) c) = c := by
  apply Lp.ext
  filter_upwards [scalarVectorMulL2_coe_ae (E := C2) volume (freeHorizontalMultiplierLInf N z)
      (scalarVectorMulL2 (E := C2) volume (freeHorizontalInverseMultiplierLInf N hz) c),
    scalarVectorMulL2_coe_ae (E := C2) volume (freeHorizontalInverseMultiplierLInf N hz) c,
    freeHorizontalMultiplierLInf_coe_ae N z, freeHorizontalInverseMultiplierLInf_coe_ae N hz]
    with xi h1 h2 h3 h4
  rw [h1, h2, h3, h4, smul_smul, freeHorizontalMultiplier_mul_inverse N hz, one_smul]

/-- Multiplication by `⟨ξ⟩² a_z(ξ)⁻¹` undoes multiplication by `⟨ξ⟩⁻² a_z(ξ)`. -/
private theorem inverseMultiplier_multiplier (N : ℝ) {z : ℂ} (hz : 0 < z.re)
    (c : WholePlaneC2L2) :
    scalarVectorMulL2 (E := C2) volume (freeHorizontalInverseMultiplierLInf N hz)
      (scalarVectorMulL2 (E := C2) volume (freeHorizontalMultiplierLInf N z) c) = c := by
  apply Lp.ext
  filter_upwards [scalarVectorMulL2_coe_ae (E := C2) volume
      (freeHorizontalInverseMultiplierLInf N hz)
      (scalarVectorMulL2 (E := C2) volume (freeHorizontalMultiplierLInf N z) c),
    scalarVectorMulL2_coe_ae (E := C2) volume (freeHorizontalMultiplierLInf N z) c,
    freeHorizontalMultiplierLInf_coe_ae N z, freeHorizontalInverseMultiplierLInf_coe_ae N hz]
    with xi h1 h2 h3 h4
  rw [h1, h2, h3, h4, smul_smul, mul_comm, freeHorizontalMultiplier_mul_inverse N hz, one_smul]

/-- `F_z F_z⁻¹ = id` on `V*`. -/
theorem freeHorizontalForm_inverse (N : ℝ) {z : ℂ} (hz : 0 < z.re)
    (u : ComplexAntiDual WholePlaneC2H1) :
    freeHorizontalForm N z (freeHorizontalFormInverse N hz u) = u := by
  ext phi
  obtain ⟨d, rfl⟩ := h1CoeffToGraph_surjective C2 phi
  rw [antiDual_apply_h1CoeffToGraph u d]
  exact (freeHorizontalForm_coeff N z _ d).trans
    (congrArg (inner ℂ d) (multiplier_inverseMultiplier N hz _))

/-- `F_z⁻¹ F_z = id` on `V`. -/
theorem freeHorizontalFormInverse_form (N : ℝ) {z : ℂ} (hz : 0 < z.re) (b : WholePlaneC2H1) :
    freeHorizontalFormInverse N hz (freeHorizontalForm N z b) = b := by
  obtain ⟨c, rfl⟩ := h1CoeffToGraph_surjective C2 b
  have hcoeff : wholePlaneH1AntiDualCoeff C2 (freeHorizontalForm N z (h1CoeffToGraph C2 c)) =
      scalarVectorMulL2 (E := C2) volume (freeHorizontalMultiplierLInf N z) c := by
    refine ext_inner_left ℂ fun d => ?_
    rw [← antiDual_apply_h1CoeffToGraph, freeHorizontalForm_coeff]
  change h1CoeffToGraph C2 (scalarVectorMulL2 (E := C2) volume
    (freeHorizontalInverseMultiplierLInf N hz) (wholePlaneH1AntiDualCoeff C2
      (freeHorizontalForm N z (h1CoeffToGraph C2 c)))) = _
  rw [hcoeff, inverseMultiplier_multiplier]

/-! ## The isomorphism -/

/-- For `re z > 0` the free form is an isomorphism from `V = H¹(ℝ²;ℂ²)` onto its antidual
`V* = H⁻¹(ℝ²;ℂ²)`, with inverse the Fourier multiplier `(z + |2πξ|² + N²)⁻¹` (§2.3 of the
paper). -/
def freeHorizontalFormEquiv (N : ℝ) {z : ℂ} (hz : 0 < z.re) :
    WholePlaneC2H1 ≃L[ℂ] ComplexAntiDual WholePlaneC2H1 :=
  ContinuousLinearEquiv.equivOfInverse (freeHorizontalForm N z) (freeHorizontalFormInverse N hz)
    (freeHorizontalFormInverse_form N hz) (freeHorizontalForm_inverse N hz)

/-- The isomorphism of the previous definition is the free form itself. -/
theorem freeHorizontalFormEquiv_apply (N : ℝ) {z : ℂ} (hz : 0 < z.re)
    (b : WholePlaneC2H1) :
    freeHorizontalFormEquiv N hz b = freeHorizontalForm N z b :=
  rfl

/-- `F_z : V → V*` is bijective for `re z > 0`. -/
theorem freeHorizontalForm_bijective (N : ℝ) {z : ℂ} (hz : 0 < z.re) :
    Function.Bijective (freeHorizontalForm N z) :=
  (freeHorizontalFormEquiv N hz).bijective

end HorizontalWeakForm

end

end FastDynamo
