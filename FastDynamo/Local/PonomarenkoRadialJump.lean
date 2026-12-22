/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Local.ModifiedBesselWronskian
public import FastDynamo.Local.PonomarenkoDispersionAnalytic

/-!
# The Bessel branches of `eq:bessel-solutions` and their jumps at `r = 1`

The proof of `lem:jump-horizontal-mode` writes the circular components `B_± = B_r ± iB_θ` of the
mode as

`B_±(r) = C_± I_ν(κr)/I_ν(κ)` for `r < 1`,  `B_±(r) = C_± K_ν(κr)/K_ν(κ)` for `r > 1`,

with `ν = 2` for `B₊` and `ν = 0` for `B₋` (`eq:bessel-solutions`).  The transmission conditions
with `S = C₊ + C₋ = 1` give `C_± = ∓(iΩ/2) I_ν(κ)K_ν(κ)`, and `Ω𝒟(κ) = -2i` turns this into

`C₊ = -I₂(κ)K₂(κ)/𝒟(κ)`,  `C₋ = I₀(κ)K₀(κ)/𝒟(κ)`.

The amplitudes `plusAmplitude`, `minusAmplitude` are defined by the last two formulas, so that
they depend on `κ` only; `plusAmplitude_eq_of_dispersion` and `minusAmplitude_eq_of_dispersion`
are the paper's formulas.  The four branches agree with the paper's.  When the denominators
`I_ν(κ)`, `K_ν(κ)` do not vanish (`BesselDenominatorsNeZero`), both branches of `B_±` take the
value `C_±` at `r = 1`, and the Wronskians give the jumps
`[B_±'] = -C_±/(I_ν(κ)K_ν(κ)) = ±1/𝒟(κ)`.

## Contents

* `plusAmplitude`, `minusAmplitude` and their normalisation `plusAmplitude_add_minusAmplitude`.
* The branches `plusInside`, `plusOutside`, `minusInside`, `minusOutside`, their values and
  derivative jumps at `r = 1`.
* The radial and angular components `B_r = (B₊ + B₋)/2`, `B_θ = (B₊ - B₋)/(2i)`, their jumps,
  and the trace `B_r(1) = S/2 = 1/2`.
-/

@[expose] public section

noncomputable section

namespace FastDynamo
namespace PonomarenkoRadialJump

open Complex

/-! ## The amplitudes `C_±` -/

/-- The denominators `I_ν(κ)`, `K_ν(κ)`, `ν ∈ {0, 2}`, of `eq:bessel-solutions` do not vanish. -/
structure BesselDenominatorsNeZero (κ : ℂ) : Prop where
  I0_ne_zero : ModifiedBessel.I0 κ ≠ 0
  K0_ne_zero : ModifiedBessel.K0 κ ≠ 0
  I2_ne_zero : ModifiedBessel.I2 κ ≠ 0
  K2_ne_zero : ModifiedBessel.K2 κ ≠ 0

/-- The amplitude `C₊ = -I₂(κ)K₂(κ)/𝒟(κ)` of `B₊`, normalised by `C₊ + C₋ = 1`. -/
def plusAmplitude (κ : ℂ) : ℂ :=
  -(ModifiedBessel.I2 κ * ModifiedBessel.K2 κ) / ponomarenkoDispersion κ

/-- The amplitude `C₋ = I₀(κ)K₀(κ)/𝒟(κ)` of `B₋`, normalised by `C₊ + C₋ = 1`. -/
def minusAmplitude (κ : ℂ) : ℂ :=
  ModifiedBessel.I0 κ * ModifiedBessel.K0 κ / ponomarenkoDispersion κ

/-- The normalisation `S = C₊ + C₋ = 1`. -/
theorem plusAmplitude_add_minusAmplitude {κ : ℂ} (hD : ponomarenkoDispersion κ ≠ 0) :
    plusAmplitude κ + minusAmplitude κ = 1 := by
  rw [plusAmplitude, minusAmplitude, ← add_div, div_eq_one_iff_eq hD,
    ponomarenkoDispersion_apply]
  ring

/-- A solution of `Ω𝒟(κ) = -2i` has `𝒟(κ) ≠ 0`. -/
theorem dispersion_ne_zero {Ω κ : ℂ} (hdisp : Ω * ponomarenkoDispersion κ = -2 * I) :
    ponomarenkoDispersion κ ≠ 0 := by
  intro h
  rw [h, mul_zero] at hdisp
  exact (mul_ne_zero (by norm_num) Complex.I_ne_zero) hdisp.symm

/-- `1/𝒟(κ) = iΩ/2` at a solution of the dispersion relation. -/
theorem inv_dispersion_eq {Ω κ : ℂ} (hdisp : Ω * ponomarenkoDispersion κ = -2 * I) :
    (ponomarenkoDispersion κ)⁻¹ = I * Ω / 2 := by
  rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_of_mul_eq_one_left]
  linear_combination (I / 2) * hdisp - Complex.I_mul_I

/-- The paper's `C₊ = -(iΩ/2) I₂(κ)K₂(κ)` (with `S = 1`). -/
theorem plusAmplitude_eq_of_dispersion {Ω κ : ℂ}
    (hdisp : Ω * ponomarenkoDispersion κ = -2 * I) :
    plusAmplitude κ = -(I * Ω / 2) * (ModifiedBessel.I2 κ * ModifiedBessel.K2 κ) := by
  rw [plusAmplitude, div_eq_mul_inv, inv_dispersion_eq hdisp]
  ring

/-- The paper's `C₋ = (iΩ/2) I₀(κ)K₀(κ)` (with `S = 1`). -/
theorem minusAmplitude_eq_of_dispersion {Ω κ : ℂ}
    (hdisp : Ω * ponomarenkoDispersion κ = -2 * I) :
    minusAmplitude κ = I * Ω / 2 * (ModifiedBessel.I0 κ * ModifiedBessel.K0 κ) := by
  rw [minusAmplitude, div_eq_mul_inv, inv_dispersion_eq hdisp]
  ring

/-! ## The branches -/

/-- `B₊(r) = C₊ I₂(κr)/I₂(κ)`, the branch of `eq:bessel-solutions` for `r < 1`. -/
def plusInside (κ r : ℂ) : ℂ :=
  plusAmplitude κ / ModifiedBessel.I2 κ * ModifiedBessel.I2 (κ * r)

/-- `B₊(r) = C₊ K₂(κr)/K₂(κ)`, the branch of `eq:bessel-solutions` for `r > 1`. -/
def plusOutside (κ r : ℂ) : ℂ :=
  plusAmplitude κ / ModifiedBessel.K2 κ * ModifiedBessel.K2 (κ * r)

/-- `B₋(r) = C₋ I₀(κr)/I₀(κ)`, the branch of `eq:bessel-solutions` for `r < 1`. -/
def minusInside (κ r : ℂ) : ℂ :=
  minusAmplitude κ / ModifiedBessel.I0 κ * ModifiedBessel.I0 (κ * r)

/-- `B₋(r) = C₋ K₀(κr)/K₀(κ)`, the branch of `eq:bessel-solutions` for `r > 1`. -/
def minusOutside (κ r : ℂ) : ℂ :=
  minusAmplitude κ / ModifiedBessel.K0 κ * ModifiedBessel.K0 (κ * r)

/-- `B₊(1) = C₊` on the interior branch. -/
theorem plusInside_one {κ : ℂ} (h : BesselDenominatorsNeZero κ) :
    plusInside κ 1 = plusAmplitude κ := by
  rw [plusInside, mul_one, div_mul_cancel₀ _ h.I2_ne_zero]

/-- `B₊(1) = C₊` on the exterior branch. -/
theorem plusOutside_one {κ : ℂ} (h : BesselDenominatorsNeZero κ) :
    plusOutside κ 1 = plusAmplitude κ := by
  rw [plusOutside, mul_one, div_mul_cancel₀ _ h.K2_ne_zero]

/-- `B₋(1) = C₋` on the interior branch. -/
theorem minusInside_one {κ : ℂ} (h : BesselDenominatorsNeZero κ) :
    minusInside κ 1 = minusAmplitude κ := by
  rw [minusInside, mul_one, div_mul_cancel₀ _ h.I0_ne_zero]

/-- `B₋(1) = C₋` on the exterior branch. -/
theorem minusOutside_one {κ : ℂ} (h : BesselDenominatorsNeZero κ) :
    minusOutside κ 1 = minusAmplitude κ := by
  rw [minusOutside, mul_one, div_mul_cancel₀ _ h.K0_ne_zero]

/-- Boundary value jump, with the paper convention `out - in`. -/
def boundaryValueJump (inside outside : ℂ → ℂ) : ℂ :=
  outside 1 - inside 1

/-- Boundary radial-derivative jump, with the paper convention `out - in`. -/
def boundaryDerivativeJump (inside outside : ℂ → ℂ) : ℂ :=
  deriv outside 1 - deriv inside 1

/-- Multiplication by a constant has that constant as its derivative at `1`. -/
theorem κ_mul_hasDerivAt (κ : ℂ) :
    HasDerivAt (fun r : ℂ ↦ κ * r) κ 1 := by
  simpa using (hasDerivAt_id (x := (1 : ℂ))).const_mul κ

/-- A complex number with strictly positive real part is nonzero. -/
theorem κ_ne_zero {κ : ℂ} (hκ : 0 < κ.re) : κ ≠ 0 := by
  intro hzero
  subst κ
  simp at hκ

/-- Chain rule at the interface radius for `r ↦ c f(κr)`, the common shape of the branches. -/
theorem hasDerivAt_const_mul_comp_one {f : ℂ → ℂ} {κ c : ℂ} (hf : DifferentiableAt ℂ f κ) :
    HasDerivAt (fun r : ℂ ↦ c * f (κ * r)) (c * (deriv f κ * κ)) 1 := by
  simpa only [Function.comp_apply] using
    (hf.hasDerivAt.comp_of_eq (1 : ℂ) (κ_mul_hasDerivAt κ) (by simp)).const_mul c

/-- `B₊'(1)` on the interior branch. -/
theorem hasDerivAt_plusInside_one {κ : ℂ} (hκ : 0 < κ.re) :
    HasDerivAt (plusInside κ)
      (plusAmplitude κ / ModifiedBessel.I2 κ * (deriv ModifiedBessel.I2 κ * κ)) 1 :=
  hasDerivAt_const_mul_comp_one
    (ModifiedBessel.I2_hasDerivAt_recurrence κ (κ_ne_zero hκ)).differentiableAt

/-- `B₊'(1)` on the exterior branch. -/
theorem hasDerivAt_plusOutside_one {κ : ℂ} (hκ : 0 < κ.re) :
    HasDerivAt (plusOutside κ)
      (plusAmplitude κ / ModifiedBessel.K2 κ * (deriv ModifiedBessel.K2 κ * κ)) 1 :=
  hasDerivAt_const_mul_comp_one (ModifiedBessel.hasDerivAt_K2 hκ).differentiableAt

/-- `B₋'(1)` on the interior branch. -/
theorem hasDerivAt_minusInside_one (κ : ℂ) :
    HasDerivAt (minusInside κ)
      (minusAmplitude κ / ModifiedBessel.I0 κ * (deriv ModifiedBessel.I0 κ * κ)) 1 :=
  hasDerivAt_const_mul_comp_one (ModifiedBessel.I0_hasDerivAt_recurrence κ).differentiableAt

/-- `B₋'(1)` on the exterior branch. -/
theorem hasDerivAt_minusOutside_one {κ : ℂ} (hκ : 0 < κ.re) :
    HasDerivAt (minusOutside κ)
      (minusAmplitude κ / ModifiedBessel.K0 κ * (deriv ModifiedBessel.K0 κ * κ)) 1 :=
  hasDerivAt_const_mul_comp_one (ModifiedBessel.hasDerivAt_K0 hκ).differentiableAt

/-- `[B₊'] = -C₊/(I₂(κ)K₂(κ))`, from the order-two Wronskian. -/
theorem plus_boundaryDerivativeJump {κ : ℂ} (hκ : 0 < κ.re) (h : BesselDenominatorsNeZero κ) :
    boundaryDerivativeJump (plusInside κ) (plusOutside κ) =
      -plusAmplitude κ / (ModifiedBessel.I2 κ * ModifiedBessel.K2 κ) := by
  have hW := ModifiedBessel.deriv_I2_mul_K2_sub_I2_mul_deriv_K2_eq_one_div hκ
  have hW' : κ * (deriv ModifiedBessel.I2 κ * ModifiedBessel.K2 κ -
      ModifiedBessel.I2 κ * deriv ModifiedBessel.K2 κ) = 1 := by
    rw [hW, mul_one_div_cancel (κ_ne_zero hκ)]
  have hI := h.I2_ne_zero
  have hK := h.K2_ne_zero
  rw [boundaryDerivativeJump, (hasDerivAt_plusOutside_one hκ).deriv,
    (hasDerivAt_plusInside_one hκ).deriv]
  field_simp
  linear_combination -plusAmplitude κ * hW'

/-- `[B₋'] = -C₋/(I₀(κ)K₀(κ))`, from the order-zero Wronskian. -/
theorem minus_boundaryDerivativeJump {κ : ℂ} (hκ : 0 < κ.re) (h : BesselDenominatorsNeZero κ) :
    boundaryDerivativeJump (minusInside κ) (minusOutside κ) =
      -minusAmplitude κ / (ModifiedBessel.I0 κ * ModifiedBessel.K0 κ) := by
  have hW := ModifiedBessel.deriv_I0_mul_K0_sub_I0_mul_deriv_K0_eq_one_div hκ
  have hW' : κ * (deriv ModifiedBessel.I0 κ * ModifiedBessel.K0 κ -
      ModifiedBessel.I0 κ * deriv ModifiedBessel.K0 κ) = 1 := by
    rw [hW, mul_one_div_cancel (κ_ne_zero hκ)]
  have hI := h.I0_ne_zero
  have hK := h.K0_ne_zero
  rw [boundaryDerivativeJump, (hasDerivAt_minusOutside_one hκ).deriv,
    (hasDerivAt_minusInside_one κ).deriv]
  field_simp
  linear_combination -minusAmplitude κ * hW'

/-- `-C₊/(I₂(κ)K₂(κ)) = 1/𝒟(κ)`. -/
theorem neg_plusAmplitude_div {κ : ℂ} (h : BesselDenominatorsNeZero κ) :
    -plusAmplitude κ / (ModifiedBessel.I2 κ * ModifiedBessel.K2 κ) =
      (ponomarenkoDispersion κ)⁻¹ := by
  have hI := h.I2_ne_zero
  have hK := h.K2_ne_zero
  rw [plusAmplitude]
  field_simp

/-- `-C₋/(I₀(κ)K₀(κ)) = -1/𝒟(κ)`. -/
theorem neg_minusAmplitude_div {κ : ℂ} (h : BesselDenominatorsNeZero κ) :
    -minusAmplitude κ / (ModifiedBessel.I0 κ * ModifiedBessel.K0 κ) =
      -(ponomarenkoDispersion κ)⁻¹ := by
  have hI := h.I0_ne_zero
  have hK := h.K0_ne_zero
  rw [minusAmplitude]
  field_simp

/-! ## Radial and angular combinations -/

/-- `B_r = (B₊ + B₋)/2` on the interior branch. -/
def radialInside (κ r : ℂ) : ℂ :=
  (plusInside κ r + minusInside κ r) / 2

/-- `B_r = (B₊ + B₋)/2` on the exterior branch. -/
def radialOutside (κ r : ℂ) : ℂ :=
  (plusOutside κ r + minusOutside κ r) / 2

/-- `B_θ = (B₊ - B₋)/(2i)` on the interior branch. -/
def angularInside (κ r : ℂ) : ℂ :=
  (plusInside κ r - minusInside κ r) / (2 * I)

/-- `B_θ = (B₊ - B₋)/(2i)` on the exterior branch. -/
def angularOutside (κ r : ℂ) : ℂ :=
  (plusOutside κ r - minusOutside κ r) / (2 * I)

/-- `[B_r] = 0`. -/
theorem radial_boundaryValueJump {κ : ℂ} (h : BesselDenominatorsNeZero κ) :
    boundaryValueJump (radialInside κ) (radialOutside κ) = 0 := by
  rw [boundaryValueJump, radialInside, radialOutside, plusInside_one h, plusOutside_one h,
    minusInside_one h, minusOutside_one h, sub_self]

/-- `[B_θ] = 0`. -/
theorem angular_boundaryValueJump {κ : ℂ} (h : BesselDenominatorsNeZero κ) :
    boundaryValueJump (angularInside κ) (angularOutside κ) = 0 := by
  rw [boundaryValueJump, angularInside, angularOutside, plusInside_one h, plusOutside_one h,
    minusInside_one h, minusOutside_one h, sub_self]

/-- `[B_r'] = ([B₊'] + [B₋'])/2 = 0`. -/
theorem radial_boundaryDerivativeJump {κ : ℂ} (hκ : 0 < κ.re)
    (h : BesselDenominatorsNeZero κ) :
    boundaryDerivativeJump (radialInside κ) (radialOutside κ) = 0 := by
  have hplus := plus_boundaryDerivativeJump hκ h
  have hminus := minus_boundaryDerivativeJump hκ h
  rw [neg_plusAmplitude_div h, boundaryDerivativeJump] at hplus
  rw [neg_minusAmplitude_div h, boundaryDerivativeJump] at hminus
  have hin : deriv (radialInside κ) 1 = (deriv (plusInside κ) 1 + deriv (minusInside κ) 1) / 2 :=
    (((hasDerivAt_plusInside_one hκ).differentiableAt.hasDerivAt.add
      (hasDerivAt_minusInside_one κ).differentiableAt.hasDerivAt).div_const 2).deriv
  have hout : deriv (radialOutside κ) 1 =
      (deriv (plusOutside κ) 1 + deriv (minusOutside κ) 1) / 2 :=
    (((hasDerivAt_plusOutside_one hκ).differentiableAt.hasDerivAt.add
      (hasDerivAt_minusOutside_one hκ).differentiableAt.hasDerivAt).div_const 2).deriv
  rw [boundaryDerivativeJump, hin, hout]
  linear_combination (1 / 2 : ℂ) * hplus + (1 / 2 : ℂ) * hminus

/-- `[B_θ'] = ([B₊'] - [B₋'])/(2i) = -i/𝒟(κ)`. -/
theorem angular_boundaryDerivativeJump {κ : ℂ} (hκ : 0 < κ.re)
    (h : BesselDenominatorsNeZero κ) :
    boundaryDerivativeJump (angularInside κ) (angularOutside κ) =
      -I * (ponomarenkoDispersion κ)⁻¹ := by
  have hplus := plus_boundaryDerivativeJump hκ h
  have hminus := minus_boundaryDerivativeJump hκ h
  rw [neg_plusAmplitude_div h, boundaryDerivativeJump] at hplus
  rw [neg_minusAmplitude_div h, boundaryDerivativeJump] at hminus
  have hin : deriv (angularInside κ) 1 =
      (deriv (plusInside κ) 1 - deriv (minusInside κ) 1) / (2 * I) :=
    (((hasDerivAt_plusInside_one hκ).differentiableAt.hasDerivAt.sub
      (hasDerivAt_minusInside_one κ).differentiableAt.hasDerivAt).div_const (2 * I)).deriv
  have hout : deriv (angularOutside κ) 1 =
      (deriv (plusOutside κ) 1 - deriv (minusOutside κ) 1) / (2 * I) :=
    (((hasDerivAt_plusOutside_one hκ).differentiableAt.hasDerivAt.sub
      (hasDerivAt_minusOutside_one hκ).differentiableAt.hasDerivAt).div_const (2 * I)).deriv
  have hI : (2 * I)⁻¹ = -I / 2 := by
    rw [mul_inv, Complex.inv_I]
    ring
  rw [boundaryDerivativeJump, hin, hout, div_eq_mul_inv, div_eq_mul_inv, hI]
  linear_combination (-I / 2) * hplus - (-I / 2) * hminus

/-- The radial trace `B_r(1) = (C₊ + C₋)/2 = 1/2`. -/
theorem radialInside_one {κ : ℂ} (h : BesselDenominatorsNeZero κ)
    (hD : ponomarenkoDispersion κ ≠ 0) : radialInside κ 1 = 1 / 2 := by
  rw [radialInside, plusInside_one h, minusInside_one h, plusAmplitude_add_minusAmplitude hD]

end PonomarenkoRadialJump
end FastDynamo
