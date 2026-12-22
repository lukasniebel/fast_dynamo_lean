/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Local.PonomarenkoRadialJump

/-!
# Real-radial boundary derivatives of the Bessel branches

`Local/PonomarenkoRadialJump.lean` formulates the boundary calculations using the
complex derivative in the radial variable.  The physical radial variable is real.  This file
bridges those two formulations by restricting a complex-differentiable function to the real
axis and applying the ordinary real derivative to the resulting map `ℝ → ℂ`.

Only pointwise interface identities at `r = 1` are recorded here.  In particular, there is no
claim about Sobolev regularity or about a globally defined eigenmode.
-/

@[expose] public section

noncomputable section

namespace FastDynamo
namespace PonomarenkoRealRadialBridge

open Complex
open PonomarenkoRadialJump

/-! ## Generic restriction bridge -/

/-- Restricting a complex-differentiable scalar function to the real axis preserves its
derivative.  This is the chain rule for the real-linear inclusion `ℝ → ℂ`. -/
theorem hasDerivAt_realRestriction
    {f : ℂ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' (x : ℂ)) :
    HasDerivAt (fun r : ℝ ↦ f (r : ℂ)) f' x :=
  hf.comp_ofReal

/-- The literal derivative of the real restriction agrees with the complex derivative at a
real point. -/
theorem deriv_realRestriction_eq
    {f : ℂ → ℂ} {x : ℝ} (hf : DifferentiableAt ℂ f (x : ℂ)) :
    deriv (fun r : ℝ ↦ f (r : ℂ)) x = deriv f (x : ℂ) :=
  (hasDerivAt_realRestriction hf.hasDerivAt).deriv

/-- Consequently, a boundary derivative jump computed after literal restriction to `ℝ` is the
same jump as the one computed using the complex derivative. -/
theorem realDerivativeJump_eq_boundaryDerivativeJump
    {inside outside : ℂ → ℂ}
    (hinside : DifferentiableAt ℂ inside (1 : ℂ))
    (houtside : DifferentiableAt ℂ outside (1 : ℂ)) :
    deriv (fun r : ℝ ↦ outside (r : ℂ)) 1 -
        deriv (fun r : ℝ ↦ inside (r : ℂ)) 1 =
      boundaryDerivativeJump inside outside := by
  rw [deriv_realRestriction_eq houtside, deriv_realRestriction_eq hinside]
  rfl

/-! ## Literal real-radial jumps -/

/-- The literal real-radial jump `[B₊'] = 1/𝒟(κ)`. -/
theorem plus_realDerivativeJump {κ : ℂ} (hκ : 0 < κ.re) (h : BesselDenominatorsNeZero κ) :
    deriv (fun r : ℝ ↦ plusOutside κ (r : ℂ)) 1 -
        deriv (fun r : ℝ ↦ plusInside κ (r : ℂ)) 1 = (ponomarenkoDispersion κ)⁻¹ := by
  rw [realDerivativeJump_eq_boundaryDerivativeJump
    (hasDerivAt_plusInside_one hκ).differentiableAt
    (hasDerivAt_plusOutside_one hκ).differentiableAt,
    plus_boundaryDerivativeJump hκ h, neg_plusAmplitude_div h]

/-- The literal real-radial jump `[B₋'] = -1/𝒟(κ)`. -/
theorem minus_realDerivativeJump {κ : ℂ} (hκ : 0 < κ.re) (h : BesselDenominatorsNeZero κ) :
    deriv (fun r : ℝ ↦ minusOutside κ (r : ℂ)) 1 -
        deriv (fun r : ℝ ↦ minusInside κ (r : ℂ)) 1 = -(ponomarenkoDispersion κ)⁻¹ := by
  rw [realDerivativeJump_eq_boundaryDerivativeJump
    (hasDerivAt_minusInside_one κ).differentiableAt
    (hasDerivAt_minusOutside_one hκ).differentiableAt,
    minus_boundaryDerivativeJump hκ h, neg_minusAmplitude_div h]

end PonomarenkoRealRadialBridge
end FastDynamo
