/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Local.PonomarenkoRadialJump
public import FastDynamo.Local.PonomarenkoGaussianFactors

/-!
# Free-`Ω` interface data

In the paper the angular speed `Ω` of the Ponomarenko jump flow
`V⁰ = 1_{r<1}(Ω r e_θ + U e₃)` (`eq:jump-flow`), `U = -Ω/(2π)`, is an *output* of the
construction: in the proof of `lem:jump-horizontal-mode` the radial parameter `κ` is chosen
first so that `Re 𝒟(κ) = 0`, and then `Ω := -2/Im 𝒟(κ)`.

This module keeps `Ω` a free parameter, with axial wavenumber `N` (the paper's case is
`N = 2π`).  It records

* the transverse transmission conditions `[B_r] = [B_θ] = [B_r'] = 0`, `[B_θ'] = Ω B_r(1)` of
  `eq:transmission-horizontal` at a free `Ω`;
* the equivalence of the dispersion relation `Ω 𝒟(κ) = -2i` (`eq:dispersion`) with the
  transmission condition `[B_θ'] = Ω B_r(1)`;
* the certificate `CertifiedInterfaceData N Ω κ` of a root of the dispersion relation at a
  free `Ω`;
* the axial speed `U = -Ω/N` and its helical cancellation `Ω + N U = 0`.

No differential equation, Sobolev membership or eigenmode is asserted here: only scalar trace
and derivative data at `r = 1`.
-/

@[expose] public section

noncomputable section

namespace FastDynamo
namespace PonomarenkoFreeOmegaInterface

open Complex
open PonomarenkoRadialJump

/-! ## The transverse transmission conditions at a free angular speed -/

/-- The transverse transmission conditions at `r = 1` with a free angular speed `Ω`:
`[B_r] = 0`, `[B_θ] = 0`, `[B_r'] = 0` and `[B_θ'] = Ω B_r(1)`, in the paper's convention
`[f] = f_out - f_in` (`eq:transmission-horizontal`).

There is no axial branch: the horizontal operator `A_w` of `eq:horizontal-induction` acts on
two-component fields. -/
structure TransverseInterfaceLaws (Ω κ : ℂ) : Prop where
  radial_value_jump :
    boundaryValueJump (radialInside κ) (radialOutside κ) = 0
  angular_value_jump :
    boundaryValueJump (angularInside κ) (angularOutside κ) = 0
  radial_derivative_jump :
    boundaryDerivativeJump (radialInside κ) (radialOutside κ) = 0
  angular_derivative_jump :
    boundaryDerivativeJump (angularInside κ) (angularOutside κ) =
      Ω * radialInside κ 1

/-- The derivation of `eq:dispersion`: for the branches of `eq:bessel-solutions` with `S = 1`,
the transmission condition `[B_θ'] = Ω B_r(1)` is equivalent to `Ω 𝒟(κ) = -2i`. -/
theorem angular_law_iff_dispersion {Ω κ : ℂ} (hκ : 0 < κ.re) (h : BesselDenominatorsNeZero κ)
    (hD : ponomarenkoDispersion κ ≠ 0) :
    boundaryDerivativeJump (angularInside κ) (angularOutside κ) = Ω * radialInside κ 1 ↔
      Ω * ponomarenkoDispersion κ = -2 * I := by
  rw [angular_boundaryDerivativeJump hκ h, radialInside_one h hD]
  constructor
  · intro hlaw
    field_simp at hlaw
    linear_combination -hlaw
  · intro hdisp
    field_simp
    linear_combination -hdisp

/-- At every right-half-plane `κ` satisfying the dispersion relation `Ω 𝒟(κ) = -2i` and with
non-zero Bessel denominators, the four free-`Ω` transverse transmission conditions hold.  This
is the "conversely" of the proof of `lem:jump-horizontal-mode`. -/
theorem transverseInterfaceLaws_of_dispersion {Ω κ : ℂ} (hκ : 0 < κ.re)
    (h : BesselDenominatorsNeZero κ) (hdisp : Ω * ponomarenkoDispersion κ = -2 * I) :
    TransverseInterfaceLaws Ω κ :=
  ⟨radial_boundaryValueJump h, angular_boundaryValueJump h, radial_boundaryDerivativeJump hκ h,
    (angular_law_iff_dispersion hκ h (dispersion_ne_zero hdisp)).2 hdisp⟩

/-! ## The axial speed -/

/-- The axial speed `U = -Ω/N` of the jump flow (`eq:jump-flow`, where `N = 2π`). -/
def jumpAxialSpeed (N Ω : ℝ) : ℝ :=
  -Ω / N

/-- The cancellation `N U = -Ω` that makes the transport-stretching term `-i(jΩ + N U)b`
vanish at the angular index `j = 1` (proof of `lem:jump-horizontal-mode`, where `N = 2π`). -/
theorem scale_mul_jumpAxialSpeed {N Ω : ℝ} (hN : N ≠ 0) :
    N * jumpAxialSpeed N Ω = -Ω := by
  have hrewrite : N * (-Ω / N) = (N / N) * (-Ω) := by
    ring
  rw [jumpAxialSpeed, hrewrite, div_self hN, one_mul]

/-! ## The free-`Ω` certificate -/

/-- All scalar data carried by a certified free-`Ω` interface root of
`lem:jump-horizontal-mode`.

The parameters are the axial wavenumber `N`, the angular speed `Ω` of the jump flow
`V⁰ = 1_{r<1}(Ω r e_θ + U e₃)` with `U = -Ω/N`, and the radial parameter `κ`, related to the
eigenvalue by `κ² = N² + λ_*`.  The angular speed is free and `κ` is not tied to `N`. -/
structure CertifiedInterfaceData (N Ω : ℝ) (κ : ℂ) : Prop where
  scale_pos :
    0 < N
  omega_pos :
    0 < Ω
  dispersion :
    (Ω : ℂ) * ponomarenkoDispersion κ = -2 * I
  kappa_re_pos :
    0 < κ.re
  spectral_growth :
    0 < ((κ ^ 2 - (N : ℂ) ^ 2).re)
  I0_ne_zero :
    ModifiedBessel.I0 κ ≠ 0
  I1_ne_zero :
    ModifiedBessel.I1 κ ≠ 0
  I2_ne_zero :
    ModifiedBessel.I2 κ ≠ 0
  K0_ne_zero :
    ModifiedBessel.K0 κ ≠ 0
  K1_ne_zero :
    ModifiedBessel.K1 κ ≠ 0
  K2_ne_zero :
    ModifiedBessel.K2 κ ≠ 0
  radial_boundary_ne_zero :
    radialInside κ 1 ≠ 0
  interface_laws :
    TransverseInterfaceLaws (Ω : ℂ) κ

/-- The denominators of `eq:bessel-solutions` do not vanish at a certified `κ`. -/
theorem CertifiedInterfaceData.denominators {N Ω : ℝ} {κ : ℂ}
    (hd : CertifiedInterfaceData N Ω κ) : BesselDenominatorsNeZero κ :=
  ⟨hd.I0_ne_zero, hd.K0_ne_zero, hd.I2_ne_zero, hd.K2_ne_zero⟩

/-- `𝒟(κ) ≠ 0` at a certified `κ`. -/
theorem CertifiedInterfaceData.dispersion_ne_zero {N Ω : ℝ} {κ : ℂ}
    (hd : CertifiedInterfaceData N Ω κ) : ponomarenkoDispersion κ ≠ 0 :=
  PonomarenkoRadialJump.dispersion_ne_zero hd.dispersion

end PonomarenkoFreeOmegaInterface
end FastDynamo
