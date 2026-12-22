/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Local.HorizontalModeContour
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# The smooth compactly supported spectral witness `f_*` of `prop:local-seed`

The proof of `prop:local-seed` in the paper: *"We choose a unit vector `x ∈ Ran P⁰`.  Since
`P⁰x = x`, density gives a unit function `f_* ∈ C_c^∞(ℝ²; ℂ²)` such that
`re ⟨P⁰f_*, f_*⟩ > 3/4`.  We choose `L_* > 0` with `supp f_* ⊂ D(0, L_*)`."*

This module carries out that step for the unperturbed projection
`P⁰ = (HorizontalMode.modeIsolation hd).projection` of `Local/HorizontalModeContour.lean`: the
Rayleigh quotient of `P⁰` is continuous away from the origin and equals one at `x`, and
`C_c^∞(ℝ²; ℂ²)` is dense in `L²(ℝ²; ℂ²)` (Mathlib's `Lp.dense_hasCompactSupport_contDiff`).

A witness is carried as a function `φ : ℝ² → ℂ²` together with its `L²` class `f`: `φ` is smooth,
has compact support contained in the open disc `D(0, L_*)`, and `f = φ` almost everywhere
(`IsSmoothWitness`).

## Contents

* `IsSmoothWitness`: `f_* ∈ C_c^∞(ℝ²; ℂ²)`, `‖f_*‖₂ = 1`, `supp f_* ⊂ D(0, L_*)`.
* `exists_smoothWitness`: for any bounded `P` fixing a unit vector and any `c < 1` there are
  `L_* ≥ 1` and a smooth witness with `c < re⟨P f_*, f_*⟩`.
* `HorizontalMode.exists_horizontalSeedWitness`: the same at `P⁰` and `x = b/‖b‖`, with the
  paper's threshold `c = 3/4`.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology ContDiff
open PonomarenkoFreeOmegaInterface

/-! ## Smooth witnesses -/

/-- **The witness clauses of `eq:local-spectral-witness` that do not involve `P_δ`.**  The smooth
function `φ : ℝ² → ℂ²` has compact support contained in the open disc `D(0, L_*)`, and its class
`f` in `L²(ℝ²; ℂ²)` is a unit vector. -/
structure IsSmoothWitness (Lstar : ℝ) (φ : WholePlane → C2) (f : WholePlaneC2L2) : Prop where
  /-- `f_*` is smooth. -/
  contDiff : ContDiff ℝ ∞ φ
  /-- `f_*` has compact support. -/
  hasCompactSupport : HasCompactSupport φ
  /-- `supp f_* ⊂ D(0, L_*)`. -/
  tsupport_subset : tsupport φ ⊆ Metric.ball (0 : WholePlane) Lstar
  /-- `f` is the `L²` class of `φ`. -/
  coe_ae : (f : WholePlane → C2) =ᵐ[volume] φ
  /-- `‖f_*‖₂ = 1`. -/
  norm_eq_one : ‖f‖ = 1

/-- A smooth witness vanishes almost everywhere where `L_* < ‖y‖`. -/
theorem IsSmoothWitness.ae_eq_zero {Lstar : ℝ} {φ : WholePlane → C2} {f : WholePlaneC2L2}
    (h : IsSmoothWitness Lstar φ f) :
    ∀ᵐ y ∂(volume : Measure WholePlane), Lstar < ‖y‖ → (f : WholePlane → C2) y = 0 := by
  filter_upwards [h.coe_ae] with y hy hyL
  rw [hy]
  refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
  have hlt := h.tsupport_subset hmem
  rw [mem_ball_zero_iff] at hlt
  exact lt_asymm hlt hyL

/-! ## The abstract witness -/

/-- The Rayleigh functional `y ↦ ‖y‖⁻²·re⟨P y, y⟩` of a bounded operator `P`. -/
def rayleighRe (P : WholePlaneC2L2 →L[ℂ] WholePlaneC2L2) (y : WholePlaneC2L2) : ℝ :=
  ‖y‖⁻¹ ^ 2 * (inner ℂ (P y) y).re

/-- The Rayleigh functional is unchanged by normalisation. -/
theorem rayleighRe_eq_re_inner_normalized (P : WholePlaneC2L2 →L[ℂ] WholePlaneC2L2)
    (g : WholePlaneC2L2) :
    (inner ℂ (P (((‖g‖⁻¹ : ℝ) : ℂ) • g)) (((‖g‖⁻¹ : ℝ) : ℂ) • g)).re = rayleighRe P g := by
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul]
  simp only [rayleighRe, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  rw [← pow_two]

/-- At a unit fixed vector of `P` the Rayleigh functional equals one. -/
theorem rayleighRe_of_norm_one (P : WholePlaneC2L2 →L[ℂ] WholePlaneC2L2)
    {x : WholePlaneC2L2} (hx : ‖x‖ = 1) (hPx : P x = x) : rayleighRe P x = 1 := by
  have hinner : (inner ℂ x x : ℂ) = ((‖x‖ : ℝ) : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K x
  rw [rayleighRe, hPx, hinner, hx]
  norm_num

/-- The Rayleigh functional is continuous away from the origin. -/
theorem continuousAt_rayleighRe (P : WholePlaneC2L2 →L[ℂ] WholePlaneC2L2)
    {x : WholePlaneC2L2} (hx : x ≠ 0) : ContinuousAt (rayleighRe P) x := by
  have hnorm : ContinuousAt (fun y : WholePlaneC2L2 => ‖y‖⁻¹ ^ 2) x :=
    ((continuous_norm.continuousAt).inv₀ (norm_ne_zero_iff.2 hx)).pow 2
  have hinner : ContinuousAt (fun y : WholePlaneC2L2 => (inner ℂ (P y) y).re) x := by
    refine (Complex.continuous_re.comp ?_).continuousAt
    exact continuous_inner.comp (P.continuous.prodMk continuous_id)
  exact hnorm.mul hinner

/--
**The smooth spectral witness.**  If a bounded operator `P` on `L²(ℝ²; ℂ²)` fixes a unit vector
`x` then, for every threshold `c < 1`, there are a radius `L_* ≥ 1` and a smooth witness
`f_* ∈ C_c^∞(ℝ²; ℂ²)` with `supp f_* ⊂ D(0, L_*)`, `‖f_*‖₂ = 1` and `c < re⟨P f_*, f_*⟩`.

This is the choice of `f_*` in the proof of `prop:local-seed`, with the paper's `c = 3/4`.  The
Rayleigh quotient of `P` exceeds `c` on a neighbourhood of `x`, which contains the class of some
`g ∈ C_c^∞(ℝ²; ℂ²)` by density, and `f_* = g/‖g‖₂`.
-/
theorem exists_smoothWitness (P : WholePlaneC2L2 →L[ℂ] WholePlaneC2L2)
    {x : WholePlaneC2L2} (hx : ‖x‖ = 1) (hPx : P x = x) {c : ℝ} (hc : c < 1) :
    ∃ (Lstar : ℝ) (φ : WholePlane → C2) (f : WholePlaneC2L2), 1 ≤ Lstar ∧
      IsSmoothWitness Lstar φ f ∧ c < (inner ℂ (P f) f).re := by
  have hxne : x ≠ 0 := by
    intro h
    rw [h, norm_zero] at hx
    exact zero_ne_one hx
  have hray : ∀ᶠ y in 𝓝 x, c < rayleighRe P y := by
    refine (continuousAt_rayleighRe P hxne).eventually (lt_mem_nhds ?_)
    rwa [rayleighRe_of_norm_one P hx hPx]
  have hdense : Dense {g : WholePlaneC2L2 | ∃ ψ : WholePlane → C2,
      (g : WholePlane → C2) =ᵐ[volume] ψ ∧ HasCompactSupport ψ ∧ ContDiff ℝ ∞ ψ} :=
    Lp.dense_hasCompactSupport_contDiff (by norm_num)
  obtain ⟨g, ⟨ψ, hgψ, hψsupp, hψsmooth⟩, hgc, hgne⟩ :=
    hdense.inter_nhds_nonempty (hray.and (isOpen_ne.mem_nhds hxne))
  have hgnorm : ‖g‖ ≠ 0 := norm_ne_zero_iff.2 hgne
  obtain ⟨R, hR⟩ := hψsupp.isBounded.subset_ball (0 : WholePlane)
  refine ⟨max R 1, ((‖g‖⁻¹ : ℝ) : ℂ) • ψ, ((‖g‖⁻¹ : ℝ) : ℂ) • g, le_max_right _ _,
    ⟨contDiff_const.smul hψsmooth, hψsupp.smul_left, ?_, ?_, ?_⟩, ?_⟩
  · exact (tsupport_smul_subset_right (fun _ => ((‖g‖⁻¹ : ℝ) : ℂ)) ψ).trans
      (hR.trans (Metric.ball_subset_ball (le_max_left _ _)))
  · filter_upwards [Lp.coeFn_smul (((‖g‖⁻¹ : ℝ) : ℂ)) g, hgψ] with y hy hψy
    rw [hy, Pi.smul_apply, Pi.smul_apply, hψy]
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ hgnorm]
  · rw [rayleighRe_eq_re_inner_normalized P g]
    exact hgc

/-! ## The witness of the horizontal seed -/

namespace HorizontalMode

/--
**The seed witness.**  At the certified interface data of the horizontal mode, the unperturbed
Riesz projection `P⁰ = (modeIsolation hd).projection` admits a unit field
`f_* ∈ C_c^∞(ℝ²; ℂ²)` supported in a disc `D(0, L_*)` with `re⟨P⁰ f_*, f_*⟩ > 3/4`.

This is the choice of `f_*` in the proof of `prop:local-seed`.  The unit vector of the
paper is `x = b/‖b‖` with `b` the eigenmode of `lem:jump-horizontal-mode`; `P⁰x = x`
because `P⁰b = b` (`modeIsolation_spec`).
-/
theorem exists_horizontalSeedWitness {N Omega : ℝ} {kappa : ℂ}
    (hd : CertifiedInterfaceData N Omega kappa) (hweak : HorizontalModeWeakIdentity hd) :
    ∃ (Lstar : ℝ) (φ : WholePlane → C2) (f : WholePlaneC2L2), 1 ≤ Lstar ∧
      IsSmoothWitness Lstar φ f ∧
      3 / 4 < (inner ℂ ((modeIsolation hd).projection f) f).re := by
  obtain ⟨-, -, hproj, -, -⟩ := modeIsolation_spec hd hweak
  set b : WholePlaneC2L2 := wholePlaneH1Embedding C2 (horizontalMode hd) with hb
  have hbne : b ≠ 0 := wholePlaneH1Embedding_horizontalMode_ne_zero hd
  have hbnorm : ‖b‖ ≠ 0 := norm_ne_zero_iff.2 hbne
  refine exists_smoothWitness (modeIsolation hd).projection
    (x := ((‖b‖⁻¹ : ℝ) : ℂ) • b) ?_ ?_ (by norm_num)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ hbnorm]
  · rw [map_smul, hproj]

end HorizontalMode

end

end FastDynamo
