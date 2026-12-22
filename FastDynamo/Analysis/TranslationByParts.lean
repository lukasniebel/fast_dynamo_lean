/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Integration by parts for the generator of a translation

Let `G` be an additive group with a finite translation-invariant measure and let `a : ℝ → G`
satisfy `a 0 = 0` (on a torus: `a t` is the translation by `t` in one coordinate direction).  A
function `w : G → ℂ` has *bounded increments* along `a` if `‖w (x + a t) - w x‖ ≤ C |t|` for
`|t| ≤ 1`, as a Lipschitz function on the torus has.  If `w` is bounded, measurable, has bounded
increments and is differentiable along `a` at almost every point with derivative `w'`, then for
every bounded weight `F` with `F x = e^{bs} F(x + a s)` (a character of the torus)

`∫ F w' = b ∫ F w`

(`integral_mul_deriv_of_translation`).  With `F` a character this says that **the weak derivative
of a Lipschitz function agrees almost everywhere with its classical derivative**, the step that
the paper uses in the proof of `lem:global-velocity`.  It is applied on the transverse two-torus
in `FastDynamo/Global/LipschitzW1Inf.lean` and on the literal three-torus in
`FastDynamo/Analysis/LiteralThreeTorusGradient.lean`.

No fundamental domain and no Fubini theorem enters: by invariance of the measure,
`s ↦ ∫ F · w(· + a s)` equals `e^{bs}` times its value at `s = 0`, and differentiating that
identity at the origin, the difference quotients being dominated by `C`, is the assertion.
-/

@[expose] public section

namespace FastDynamo

open MeasureTheory Filter Topology

/-- The slope at the origin of a complex-valued function of a real variable. -/
theorem slope_zero_eq_div_complex (f : ℝ → ℂ) (s : ℝ) : slope f 0 s = (f s - f 0) / (s : ℂ) := by
  show (s - 0)⁻¹ • (f s - f 0) = _
  rw [sub_zero, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]

/-- **Integration by parts along a translation.**  Let `w` be bounded and measurable, with
increments `‖w (x + a t) - w x‖ ≤ C |t|` for `|t| ≤ 1` and derivative `w'` along `a` at almost
every point.  If the bounded measurable weight `F` satisfies the translation law
`F x = e^{bs} F(x + a s)`, then `∫ F w' = b ∫ F w`. -/
theorem integral_mul_deriv_of_translation {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd G] {μ : Measure G} [IsFiniteMeasure μ] [μ.IsAddRightInvariant]
    {a : ℝ → G} (ha : a 0 = 0) {F w w' : G → ℂ} (hF : Measurable F) (hF1 : ∀ x, ‖F x‖ ≤ 1)
    (hw : Measurable w) {M : ℝ} (hM : ∀ x, ‖w x‖ ≤ M) {C : ℝ}
    (hC : ∀ (x : G) (t : ℝ), |t| ≤ 1 → ‖w (x + a t) - w x‖ ≤ C * |t|)
    (hderiv : ∀ᵐ x ∂μ, HasDerivAt (fun t : ℝ ↦ w (x + a t)) (w' x) 0) {b : ℂ}
    (hFtrans : ∀ (s : ℝ) (x : G), F x = Complex.exp (b * (s : ℂ)) * F (x + a s)) :
    (∫ x, F x * w' x ∂μ) = b * ∫ x, F x * w x ∂μ := by
  -- integrability of every translate
  have hInt : ∀ s : ℝ, Integrable (fun x ↦ F x * w (x + a s)) μ := fun s ↦ by
    refine Integrable.of_bound
      (hF.mul (hw.comp (measurable_add_const _))).aestronglyMeasurable M
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hF1 x)).trans (hM _)
  have hInt0 : Integrable (fun x ↦ F x * w x) μ := by simpa [ha] using hInt 0
  -- the translation law for the tested integral
  have hJ : ∀ s : ℝ, (∫ x, F x * w (x + a s) ∂μ) =
      Complex.exp (b * (s : ℂ)) * ∫ x, F x * w x ∂μ := by
    intro s
    rw [← integral_const_mul, ← integral_add_right_eq_self
      (fun y ↦ Complex.exp (b * (s : ℂ)) * (F y * w y)) (a s)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    show F x * w (x + a s) = Complex.exp (b * (s : ℂ)) * (F (x + a s) * w (x + a s))
    rw [← mul_assoc, ← hFtrans s x]
  -- the derivative of the tested integral at the origin
  have hslope : HasDerivAt (fun s : ℝ ↦ ∫ x, F x * w (x + a s) ∂μ)
      (b * ∫ x, F x * w x ∂μ) 0 := by
    rw [funext hJ]
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ b * (s : ℂ)) (b * 1) 0 := h1.const_mul b
    simpa using h2.cexp.mul_const (∫ x, F x * w x ∂μ)
  -- a sequence of nonzero parameters tending to zero
  have hτpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n ↦ by positivity
  have hτle : ∀ n : ℕ, |1 / ((n : ℝ) + 1)| ≤ 1 := by
    intro n
    rw [abs_of_pos (hτpos n), div_le_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hτne : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun n ↦ (hτpos n).ne')
  -- first limit: the slope of the tested integral
  have hlim1 : Tendsto (fun n : ℕ ↦ ((∫ x, F x * w (x + a (1 / ((n : ℝ) + 1))) ∂μ)
      - ∫ x, F x * w x ∂μ) / ((1 / ((n : ℝ) + 1) : ℝ) : ℂ))
      atTop (𝓝 (b * ∫ x, F x * w x ∂μ)) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp hslope).comp hτne).congr fun n ↦ ?_
    rw [Function.comp_apply, slope_zero_eq_div_complex, ha]
    simp only [add_zero]
  -- second limit: dominated convergence of the difference quotients
  have hlim2 : Tendsto (fun n : ℕ ↦ ∫ x, F x * ((w (x + a (1 / ((n : ℝ) + 1))) - w x) /
      ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) ∂μ) atTop (𝓝 (∫ x, F x * w' x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C) (fun n ↦ ?_)
      (integrable_const C) (fun n ↦ ?_) ?_
    · exact (hF.mul (((hw.comp (measurable_add_const _)).sub hw).div_const
        _)).aestronglyMeasurable
    · filter_upwards with x
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (by positivity) (hF1 x)).trans ?_
      rw [div_le_iff₀ (abs_pos.mpr (hτpos n).ne')]
      exact hC x _ (hτle n)
    · filter_upwards [hderiv] with x hd
      refine Tendsto.const_mul (F x)
        (((hasDerivAt_iff_tendsto_slope.mp hd).comp hτne).congr fun n ↦ ?_)
      rw [Function.comp_apply, slope_zero_eq_div_complex, ha, add_zero]
  -- the two limits agree
  refine tendsto_nhds_unique (hlim2.congr fun n ↦ ?_) hlim1
  rw [← integral_sub (hInt _) hInt0, ← integral_div]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp only; ring)

end FastDynamo
