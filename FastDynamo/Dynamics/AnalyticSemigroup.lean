/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Dynamics.SemigroupRestriction
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Analytic semigroups

A strongly continuous semigroup `S` on a complex Banach space is *analytic of angle
`δ ∈ (0, π/2]`* if it extends to a holomorphic operator-valued map on the open sector
`Σ_δ = {z ≠ 0, |arg z| < δ}` that obeys the semigroup law there and is strongly continuous
at `0` in every smaller sector (Engel–Nagel, *One-Parameter Semigroups for Linear Evolution
Equations*, Definition II.4.5).  This is the notion of analyticity in the paper's
Lemma A.1 (`lem:semigroup-spectral-growth`).

* `openSector δ` is the sector `Σ_δ`.
* `AnalyticExtension S δ` bundles an extension `toFun : ℂ → X →L[ℂ] X` with the four
  properties of the definition: agreement with `S` on `[0, ∞)`, the semigroup law on
  `Σ_δ`, holomorphy on `Σ_δ` in the operator norm, and strong continuity at `0` within
  each `Σ_δ'`, `δ' < δ`.
* `IsAnalyticSemigroup S δ` says `0 < δ ≤ π/2` and an analytic extension of angle `δ`
  exists.
* `isOpen_openSector`, `isPreconnected_openSector`: for `δ ≤ π` the sector is open and
  preconnected (it is the polar image of `(0, ∞) × (-δ, δ)`).
-/

@[expose] public section

namespace FastDynamo

open Filter Topology

universe u

/-- The open sector `Σ_δ = {z ∈ ℂ | z ≠ 0, |arg z| < δ}` of half-opening `δ` around the
positive real axis. -/
def openSector (δ : ℝ) : Set ℂ := {z : ℂ | z ≠ 0 ∧ |Complex.arg z| < δ}

/-- A holomorphic extension of a strongly continuous semigroup `S` to the open sector
`openSector δ`, in the sense of Engel–Nagel, Definition II.4.5: an operator-valued map that
agrees with `S` on `[0, ∞)`, obeys the semigroup law on the sector, is holomorphic there in
the operator norm, and converges strongly to the identity at `0` within every smaller
sector. -/
structure AnalyticExtension {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (S : StronglyContinuousSemigroup X) (δ : ℝ) where
  /-- The extended operator family. -/
  toFun : ℂ → X →L[ℂ] X
  /-- Agreement with the semigroup at nonnegative real times. -/
  toFun_ofReal : ∀ t : NNReal, toFun ((t : ℝ) : ℂ) = S t
  /-- The semigroup law on the sector. -/
  toFun_add : ∀ z ∈ openSector δ, ∀ w ∈ openSector δ,
    toFun (z + w) = (toFun z).comp (toFun w)
  /-- Holomorphy on the sector, in the operator norm. -/
  differentiableOn : DifferentiableOn ℂ toFun (openSector δ)
  /-- Strong continuity at `0` within every smaller sector. -/
  tendsto_zero : ∀ δ' : ℝ, 0 < δ' → δ' < δ → ∀ x : X,
    Tendsto (fun z ↦ toFun z x) (𝓝[openSector δ'] 0) (𝓝 x)

/-- A strongly continuous semigroup is *analytic of angle `δ`* if `0 < δ ≤ π/2` and it has
a holomorphic extension to `openSector δ` (Engel–Nagel, Definition II.4.5). -/
def IsAnalyticSemigroup {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (S : StronglyContinuousSemigroup X) (δ : ℝ) : Prop :=
  0 < δ ∧ δ ≤ Real.pi / 2 ∧ Nonempty (AnalyticExtension S δ)

/-- For `δ ≤ π` the sector `openSector δ` is open: it is the preimage of `(-δ, δ)` under
`Complex.arg` inside the slit plane, where `arg` is continuous. -/
theorem isOpen_openSector {δ : ℝ} (hδ : δ ≤ Real.pi) : IsOpen (openSector δ) := by
  have hcont : ContinuousOn Complex.arg Complex.slitPlane := fun z hz ↦
    (Complex.continuousAt_arg hz).continuousWithinAt
  have heq : openSector δ = Complex.slitPlane ∩ Complex.arg ⁻¹' Set.Ioo (-δ) δ := by
    ext z
    simp only [openSector, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_Ioo, Complex.mem_slitPlane_iff_arg, abs_lt]
    constructor
    · rintro ⟨hz, h1, h2⟩
      exact ⟨⟨by linarith, hz⟩, h1, h2⟩
    · rintro ⟨⟨_, hz⟩, h1, h2⟩
      exact ⟨hz, h1, h2⟩
  rw [heq]
  exact hcont.isOpen_inter_preimage Complex.isOpen_slitPlane isOpen_Ioo

/-- For `δ ≤ π` the sector `openSector δ` is preconnected: it is the image of the
connected set `(0, ∞) × (-δ, δ)` under the polar parametrisation `(r, θ) ↦ r e^{iθ}`. -/
theorem isPreconnected_openSector {δ : ℝ} (hδ : δ ≤ Real.pi) :
    IsPreconnected (openSector δ) := by
  have heq : openSector δ = (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) ''
      (Set.Ioi 0 ×ˢ Set.Ioo (-δ) δ) := by
    ext z
    simp only [openSector, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_Ioi,
      Set.mem_Ioo, Prod.exists]
    constructor
    · rintro ⟨hz, hlt⟩
      exact ⟨‖z‖, Complex.arg z, ⟨norm_pos_iff.mpr hz, (abs_lt.mp hlt)⟩,
        Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨r, θ, ⟨hr, h1, h2⟩, rfl⟩
      refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _), ?_⟩
      have hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
      have harg : Complex.arg (Complex.exp (θ * Complex.I)) = θ := by
        rw [Complex.exp_mul_I]
        exact Complex.arg_cos_add_sin_mul_I hθ
      rw [Complex.arg_real_mul _ hr, harg, abs_lt]
      exact ⟨h1, h2⟩
  rw [heq]
  refine (isPreconnected_Ioi.prod isPreconnected_Ioo).image _ ?_
  exact (Continuous.continuousOn (by fun_prop))

end FastDynamo
