/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Dynamics.HilleYosida.OperatorExp
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Exponentials of bounded operators and resolvent bounds on a half-plane

`norm_exp_le_of_resolvent_bound`: if a bounded operator `B` on a complex Banach space has the
open right half-plane in its resolvent set and `‖w‖ ‖R(w, B)‖ ≤ M` there, then
`‖exp B‖ ≤ (e / 2) M²`.  The constant does not involve `‖B‖`, so the estimate is uniform over
the Yosida approximants of a sectorial operator.

The proof is the Cauchy integral of the holomorphic functional calculus (Engel–Nagel, *One-Parameter
Semigroups for Linear Evolution Equations*, Definition II.4.2 and Corollary III.5.15), integrated
by parts once so that it converges absolutely on a vertical line:

`2 π exp B = ∫ exp (c + i s) R(c + i s, B)² ds`,  `c > 0`.

* `integral_exp_smul_resolvent_sq_const`: the right-hand side does not depend on `c > 0`, since
  its derivative in `c` is the integral of a total derivative in `s`.
* `two_pi_smul_exp_eq_integral`: for `c = ‖B‖ + 2` the identity is the Fourier inversion formula
  for `t ↦ t₊ e^{-c t} exp (t B)`, whose transform is `R(c + 2 π i ξ, B)²`.
* At `c = 1` the integrand is at most `e M² / (1 + s²)`.
-/

@[expose] public section

namespace FastDynamo

open Filter Topology MeasureTheory NormedSpace
open scoped FourierTransform

universe u

namespace HilleYosida

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- The point `c + i s` of the vertical line through `c`. -/
noncomputable def verticalLine (c s : ℝ) : ℂ := (c : ℂ) + (s : ℂ) * Complex.I

@[simp] theorem verticalLine_re (c s : ℝ) : (verticalLine c s).re = c := by
  simp [verticalLine]

@[simp] theorem verticalLine_im (c s : ℝ) : (verticalLine c s).im = s := by
  simp [verticalLine]

/-- `|c + i s|² = c² + s²`. -/
theorem norm_verticalLine_sq (c s : ℝ) : ‖verticalLine c s‖ ^ 2 = c ^ 2 + s ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- `s ↦ (c² + s²)⁻¹` is integrable on the line for `c > 0`. -/
theorem integrable_inv_sq_add_sq {c : ℝ} (hc : 0 < c) :
    Integrable fun s : ℝ ↦ (c ^ 2 + s ^ 2)⁻¹ := by
  have h := (integrable_inv_one_add_sq.comp_div hc.ne').const_mul (c ^ 2)⁻¹
  refine h.congr (Eventually.of_forall fun s ↦ ?_)
  have : c ^ 2 + s ^ 2 ≠ 0 := by positivity
  show (c ^ 2)⁻¹ * (1 + (s / c) ^ 2)⁻¹ = _
  field_simp

section Resolvent

variable {B : X →L[ℂ] X} {M : ℝ}
  (hB : ∀ w : ℂ, 0 < w.re → w ∈ resolventSet ℂ B ∧ ‖w‖ * ‖resolvent B w‖ ≤ M)

include hB

omit [CompleteSpace X] in
/-- On the line `Re w = c > 0`, `‖R(w)‖² ≤ M² / (c² + s²)`. -/
theorem norm_resolvent_verticalLine_sq_le {c : ℝ} (hc : 0 < c) (s : ℝ) :
    ‖resolvent B (verticalLine c s)‖ ^ 2 ≤ M ^ 2 * (c ^ 2 + s ^ 2)⁻¹ := by
  have hpos : 0 < c ^ 2 + s ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos, ← norm_verticalLine_sq, ← mul_pow, mul_comm]
  exact pow_le_pow_left₀ (by positivity) (hB _ (by simpa using hc)).2 2

/-- The derivative of `w ↦ exp w • R(w)²` is `exp w • (R(w)² - 2 R(w)³)`. -/
theorem hasDerivAt_exp_smul_resolvent_sq {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt (fun z : ℂ ↦ Complex.exp z • resolvent B z ^ 2)
      (Complex.exp w • (resolvent B w ^ 2 - 2 • resolvent B w ^ 3)) w := by
  have hR := spectrum.hasDerivAt_resolvent_const_left (hB w hw).1
  have h2 := hR.mul hR
  have h := (Complex.hasDerivAt_exp w).smul h2
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_deriv ?_
  · simp [sq]
  · rw [← smul_add]
    congr 1
    noncomm_ring

/-- **The Cauchy integral on a vertical line does not depend on the line.** -/
theorem integral_exp_smul_resolvent_sq_const {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') :
    ∫ s : ℝ, Complex.exp (verticalLine c s) • resolvent B (verticalLine c s) ^ 2 =
      ∫ s : ℝ, Complex.exp (verticalLine c' s) • resolvent B (verticalLine c' s) ^ 2 := by
  set g : ℂ → X →L[ℂ] X := fun w ↦ Complex.exp w • resolvent B w ^ 2 with hg
  set g' : ℂ → X →L[ℂ] X := fun w ↦
    Complex.exp w • (resolvent B w ^ 2 - 2 • resolvent B w ^ 3) with hg'
  have hM : 0 ≤ M := (by positivity : 0 ≤ ‖(1 : ℂ)‖ * ‖resolvent B (1 : ℂ)‖).trans
    (hB 1 (by simp)).2
  have hgd : ∀ w : ℂ, 0 < w.re → HasDerivAt g (g' w) w := fun w hw ↦
    hasDerivAt_exp_smul_resolvent_sq hB hw
  have hlineS : ∀ a s : ℝ, HasDerivAt (fun x : ℝ ↦ verticalLine a x) Complex.I s := by
    intro a s
    simpa [verticalLine] using!
      ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I).const_add (a : ℂ)
  have hlineC : ∀ a s : ℝ, HasDerivAt (fun x : ℝ ↦ verticalLine x s) 1 a := by
    intro a s
    simpa [verticalLine] using!
      (Complex.ofRealCLM.hasDerivAt (x := a)).add_const ((s : ℂ) * Complex.I)
  have hRc : ∀ w : ℂ, 0 < w.re → ContinuousAt (fun z ↦ resolvent B z) w := fun w hw ↦
    (spectrum.hasDerivAt_resolvent_const_left (hB w hw).1).continuousAt
  have hcont : ∀ a : ℝ, 0 < a → Continuous fun s : ℝ ↦ g (verticalLine a s) := fun a ha ↦
    continuous_iff_continuousAt.2 fun s ↦
      (hgd _ (by simpa using ha)).continuousAt.comp (hlineS a s).continuousAt
  have hcont' : ∀ a : ℝ, 0 < a → Continuous fun s : ℝ ↦ g' (verticalLine a s) := fun a ha ↦
    continuous_iff_continuousAt.2 fun s ↦ by
      have h1 := (hRc (verticalLine a s) (by simpa using ha))
      have h2 : ContinuousAt g' (verticalLine a s) :=
        (Complex.continuous_exp.continuousAt).smul
          ((h1.pow 2).sub ((h1.pow 3).const_smul 2))
      exact h2.comp (hlineS a s).continuousAt
  -- bounds
  have hRle : ∀ a s : ℝ, 0 < a → ‖resolvent B (verticalLine a s)‖ ≤ M / a := by
    intro a s ha
    rw [le_div_iff₀ ha, mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      (hB (verticalLine a s) (by simpa using ha)).2
    simpa using Complex.re_le_norm (verticalLine a s)
  have hgb : ∀ a s : ℝ, 0 < a →
      ‖g (verticalLine a s)‖ ≤ Real.exp a * M ^ 2 * (a ^ 2 + s ^ 2)⁻¹ := by
    intro a s ha
    simp only [hg, norm_smul, Complex.norm_exp, verticalLine_re, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_pow_le' _ two_pos).trans
      (norm_resolvent_verticalLine_sq_le hB ha s)) (Real.exp_pos a).le
  have hgb' : ∀ a s : ℝ, 0 < a →
      ‖g' (verticalLine a s)‖ ≤
        Real.exp a * ((1 + 2 * (M / a)) * (M ^ 2 * (a ^ 2 + s ^ 2)⁻¹)) := by
    intro a s ha
    simp only [hg', norm_smul, Complex.norm_exp, verticalLine_re]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos a).le
    set R := resolvent B (verticalLine a s)
    have h2 := norm_resolvent_verticalLine_sq_le hB ha s
    have h3 : ‖R ^ 3‖ ≤ (M / a) * ‖R‖ ^ 2 := by
      calc ‖R ^ 3‖ = ‖R * R ^ 2‖ := by rw [pow_succ']
        _ ≤ ‖R‖ * ‖R‖ ^ 2 := (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left (norm_pow_le' _ two_pos) (norm_nonneg _))
        _ ≤ (M / a) * ‖R‖ ^ 2 := mul_le_mul_of_nonneg_right (hRle a s ha) (by positivity)
    calc ‖R ^ 2 - 2 • R ^ 3‖ ≤ ‖R ^ 2‖ + ‖2 • R ^ 3‖ := norm_sub_le _ _
      _ ≤ ‖R‖ ^ 2 + 2 * ((M / a) * ‖R‖ ^ 2) := by
          refine add_le_add (norm_pow_le' _ two_pos) ?_
          refine (norm_nsmul_le).trans ?_
          push_cast
          linarith
      _ = (1 + 2 * (M / a)) * ‖R‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hint : ∀ a : ℝ, 0 < a → Integrable fun s : ℝ ↦ g (verticalLine a s) := fun a ha ↦
    ((integrable_inv_sq_add_sq ha).const_mul _).mono' (hcont a ha).aestronglyMeasurable
      (Eventually.of_forall fun s ↦ hgb a s ha)
  have hint' : ∀ a : ℝ, 0 < a → Integrable fun s : ℝ ↦ g' (verticalLine a s) := fun a ha ↦
    (((integrable_inv_sq_add_sq ha).const_mul (M ^ 2)).const_mul (1 + 2 * (M / a))
      |>.const_mul (Real.exp a)).mono' (hcont' a ha).aestronglyMeasurable
      (Eventually.of_forall fun s ↦ hgb' a s ha)
  -- the derivative in `s` integrates to zero
  have hzero : ∀ a : ℝ, 0 < a → ∫ s : ℝ, g' (verticalLine a s) = 0 := by
    intro a ha
    have hd : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ g (verticalLine a x))
        (Complex.I • g' (verticalLine a s)) s := fun s ↦
      (hgd (verticalLine a s) (by simpa using ha)).scomp s (hlineS a s)
    have h := integral_eq_zero_of_hasDerivAt_of_integrable hd ((hint' a ha).smul Complex.I)
      (hint a ha)
    rw [integral_smul] at h
    exact (smul_eq_zero.1 h).resolve_left Complex.I_ne_zero
  -- the derivative in `c` vanishes
  have hderiv : ∀ a : ℝ, 0 < a →
      HasDerivAt (fun x : ℝ ↦ ∫ s : ℝ, g (verticalLine x s)) 0 a := by
    intro a ha
    have hs : Set.Ioo (a / 2) (2 * a) ∈ 𝓝 a := Ioo_mem_nhds (by linarith) (by linarith)
    have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun x s ↦ g (verticalLine x s)) (F' := fun x s ↦ g' (verticalLine x s))
      (bound := fun s ↦ Real.exp (2 * a) * ((1 + 2 * (M / (a / 2))) *
        (M ^ 2 * ((a / 2) ^ 2 + s ^ 2)⁻¹))) hs ?_ (hint a ha)
      (hcont' a ha).aestronglyMeasurable (Eventually.of_forall fun s x hx ↦ ?_)
      (((integrable_inv_sq_add_sq (half_pos ha)).const_mul (M ^ 2)).const_mul _
        |>.const_mul _) (Eventually.of_forall fun s x hx ↦ ?_)).2
    · rwa [hzero a ha] at h
    · filter_upwards [hs] with x hx
      exact (hcont x (by linarith [hx.1])).aestronglyMeasurable
    · have hx0 : 0 < x := by linarith [hx.1]
      refine (hgb' x s hx0).trans ?_
      have h1 : Real.exp x ≤ Real.exp (2 * a) := Real.exp_le_exp.2 hx.2.le
      have h2 : M / x ≤ M / (a / 2) := div_le_div_of_nonneg_left hM (half_pos ha) hx.1.le
      have h3 : (x ^ 2 + s ^ 2)⁻¹ ≤ ((a / 2) ^ 2 + s ^ 2)⁻¹ := by
        have := hx.1.le
        gcongr
      gcongr
    · have hx0 : 0 < x := by linarith [hx.1]
      simpa [Function.comp_def] using
        (hgd (verticalLine x s) (by simpa using hx0)).scomp x (hlineC x s)
  have h := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun a ha ↦ (hderiv a ha).hasDerivWithinAt) (fun a _ ↦ by simp) hc' hc
  rw [zero_mul] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-- **The exponential as a Cauchy integral on a vertical line**: with `c = ‖B‖ + 2`,
`2 π exp B = ∫ exp (c + i s) R(c + i s)² ds`. -/
theorem two_pi_smul_exp_eq_integral :
    ((2 * Real.pi : ℝ) : ℂ) • exp B =
      ∫ s : ℝ, Complex.exp (verticalLine (‖B‖ + 2) s) •
        resolvent B (verticalLine (‖B‖ + 2) s) ^ 2 := by
  set c : ℝ := ‖B‖ + 2 with hcdef
  have hc : 0 < c := by positivity
  set E : ℝ → X →L[ℂ] X := fun t ↦ exp (t • B) with hE
  have hEd : ∀ t : ℝ, HasDerivAt E (E t * B) t := fun t ↦
    (hasStrictDerivAt_exp_smul_const (𝕂 := ℝ) B t).hasDerivAt
  have hEn : ∀ t : ℝ, 0 ≤ t → ‖E t‖ ≤ Real.exp (t * ‖B‖) := fun t ht ↦ by
    have h := norm_exp_le (t • B)
    rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at h
  set f : ℝ → X →L[ℂ] X := fun t ↦ ((max t 0 * Real.exp (-c * t) : ℝ) : ℂ) • E t with hf
  have hEc : Continuous E := continuous_iff_continuousAt.2 fun t ↦ (hEd t).continuousAt
  have hfc : Continuous f := by
    refine Continuous.smul (Complex.continuous_ofReal.comp ?_) hEc
    fun_prop
  have hf0 : ∀ t : ℝ, t ∉ Set.Ioi (0 : ℝ) → f t = 0 := by
    intro t ht
    simp [hf, max_eq_right (not_lt.1 ht)]
  have hdecay : ∀ t : ℝ, 0 < t → t * Real.exp (-c * t) * ‖E t‖ ≤ Real.exp (-t) := by
    intro t ht
    have h1 : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    calc t * Real.exp (-c * t) * ‖E t‖
        ≤ Real.exp t * Real.exp (-c * t) * Real.exp (t * ‖B‖) := by
          gcongr
          exact hEn t ht.le
      _ = Real.exp (-t) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          rw [hcdef]
          ring
  have hfn : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ Real.exp (-t) := by
    intro t ht
    have h := hdecay t ht
    rw [hf]
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, max_eq_left ht.le]
    rwa [abs_of_nonneg (by positivity)]
  have hfi : Integrable f := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (f := f)
      (s := Set.Ioi (0 : ℝ)) ?_ hf0
    refine Integrable.mono' (integrableOn_exp_neg_Ioi 0) hfc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hfn t ht
  -- the Fourier transform of `f`
  have hFf : ∀ ξ : ℝ, 𝓕 f ξ = resolvent B (verticalLine c (2 * Real.pi * ξ)) ^ 2 := by
    intro ξ
    set w := verticalLine c (2 * Real.pi * ξ) with hw
    have hwre : w.re = c := by simp [hw]
    have hwr := (hB w (by rw [hwre]; exact hc)).1
    set R := resolvent B w with hR
    have hinv : (B - w • 1) * R = -1 := by
      have h : (algebraMap ℂ (X →L[ℂ] X) w - B) * R = 1 := by
        rw [hR, resolvent]
        exact Ring.mul_inverse_cancel _ hwr
      rw [Algebra.algebraMap_eq_smul_one] at h
      rw [← neg_sub, neg_mul, h]
    set P : ℝ → X →L[ℂ] X := fun t ↦ Complex.exp (-w * t) • E t with hP
    have hPd : ∀ t : ℝ, HasDerivAt P (P t * (B - w • 1)) t := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ ↦ Complex.exp (-w * x)) (Complex.exp (-w * t) * -w) t := by
        have := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-w)).cexp
        simpa using this
      refine (h1.smul (hEd t)).congr_deriv ?_
      simp only [hP, mul_sub, mul_smul_comm, mul_one, smul_mul_assoc, smul_smul]
      rw [mul_neg, neg_smul, mul_comm w]
      abel
    have hPn : ∀ t : ℝ, ‖P t‖ = Real.exp (-c * t) * ‖E t‖ := by
      intro t
      rw [hP]
      simp only [norm_smul, Complex.norm_exp]
      congr 2
      simp [hwre]
    have hanti : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ -(x • (P x * R) + P x * R ^ 2)) (t • P t) t := by
      intro t
      have h1 := (hPd t).mul_const R
      have h2 := (hPd t).mul_const (R ^ 2)
      refine (((hasDerivAt_id t).smul h1).add h2).neg.congr_deriv ?_
      have e1 : P t * (B - w • 1) * R = -P t := by rw [mul_assoc, hinv]; simp
      have e2 : P t * (B - w • 1) * R ^ 2 = -(P t * R) := by
        rw [sq, ← mul_assoc, e1, neg_mul]
      rw [e1, e2]
      simp only [id_eq, one_smul, smul_neg]
      abel
    have hPt : ∀ t : ℝ, 0 < t → ‖t • P t‖ ≤ Real.exp (-t) := by
      intro t ht
      rw [norm_smul, hPn, Real.norm_eq_abs, abs_of_pos ht, ← mul_assoc]
      exact hdecay t ht
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have ht1 : Tendsto (fun t : ℝ ↦ t • P t) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hexp0
      filter_upwards [eventually_gt_atTop 0] with t ht
      exact hPt t ht
    have ht2 : Tendsto P atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hexp0
      filter_upwards [eventually_ge_atTop 1] with t ht
      refine le_trans ?_ (hPt t (by linarith))
      rw [norm_smul t, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      exact le_mul_of_one_le_left (norm_nonneg _) ht
    have hlim : Tendsto (fun x : ℝ ↦ -(x • (P x * R) + P x * R ^ 2)) atTop (𝓝 0) := by
      have h := ((ht1.mul_const R).add (ht2.mul_const (R ^ 2))).neg
      simpa [smul_mul_assoc] using h
    have hfP : ∀ t ∈ Set.Ioi (0 : ℝ),
        Complex.exp (((-2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I) • f t = t • P t := by
      intro t ht
      simp only [hf, hP, max_eq_left (le_of_lt ht), smul_smul]
      rw [← Complex.coe_smul t, smul_smul]
      congr 1
      push_cast
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      rw [hw, verticalLine]
      push_cast
      ring
    have hPint : IntegrableOn (fun t : ℝ ↦ t • P t) (Set.Ioi 0) := by
      refine Integrable.mono' (integrableOn_exp_neg_Ioi 0) ?_ ?_
      · exact (continuous_id.smul (continuous_iff_continuousAt.2
          fun t ↦ (hPd t).continuousAt)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact hPt t ht
    rw [Real.fourier_real_eq_integral_exp_smul,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (0 : ℝ))
        (fun t ht ↦ by rw [hf0 t ht, smul_zero]),
      setIntegral_congr_fun measurableSet_Ioi hfP,
      integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hanti t) hPint hlim]
    simp [hP, hE]
  have hFi : Integrable (𝓕 f) := by
    have h : 𝓕 f = fun ξ : ℝ ↦ resolvent B (verticalLine c (2 * Real.pi * ξ)) ^ 2 := funext hFf
    rw [h]
    have hcontR : Continuous fun s : ℝ ↦ resolvent B (verticalLine c s) ^ 2 := by
      refine Continuous.pow (continuous_iff_continuousAt.2 fun s ↦ ?_) 2
      have hline : Continuous (verticalLine c) := by unfold verticalLine; fun_prop
      exact ContinuousAt.comp (f := verticalLine c) (g := fun z ↦ resolvent B z)
        (spectrum.hasDerivAt_resolvent_const_left
          (hB (verticalLine c s) (by simpa using hc)).1).continuousAt hline.continuousAt
    have hi : Integrable fun s : ℝ ↦ resolvent B (verticalLine c s) ^ 2 :=
      ((integrable_inv_sq_add_sq hc).const_mul (M ^ 2)).mono' hcontR.aestronglyMeasurable
        (Eventually.of_forall fun s ↦ (norm_pow_le' _ two_pos).trans
          (norm_resolvent_verticalLine_sq_le hB hc s))
    exact hi.comp_mul_left' (by positivity)
  have hinvF := congrFun (hfc.fourierInv_fourier_eq hfi hFi) 1
  rw [Real.fourierInv_eq'] at hinvF
  have hf1 : f 1 = Complex.exp (-c) • exp B := by
    simp [hf, hE]
  set G : ℝ → X →L[ℂ] X := fun s ↦ Complex.exp (verticalLine c s) •
    resolvent B (verticalLine c s) ^ 2 with hG
  have hsub : ∫ ξ : ℝ, G (2 * Real.pi * ξ) = Complex.exp c • f 1 := by
    rw [← hinvF, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp only [hG, hFf, smul_smul]
    congr 1
    rw [← Complex.exp_add]
    congr 1
    simp [verticalLine]
  rw [Measure.integral_comp_mul_left G (2 * Real.pi), hf1, smul_smul, ← Complex.exp_add,
    add_neg_cancel, Complex.exp_zero, one_smul] at hsub
  rw [← hsub, Complex.coe_smul, smul_smul, abs_of_pos (by positivity),
    mul_inv_cancel₀ (by positivity), one_smul]

/-- **Resolvent bound on a half-plane implies a bound of the exponential.**  If the right
half-plane lies in the resolvent set of the bounded operator `B` and `‖w‖ ‖R(w, B)‖ ≤ M` for
`Re w > 0`, then `‖exp B‖ ≤ (e / 2) M²`. -/
theorem norm_exp_le_of_resolvent_bound : ‖exp B‖ ≤ Real.exp 1 / 2 * M ^ 2 := by
  have hrep := two_pi_smul_exp_eq_integral hB
  rw [integral_exp_smul_resolvent_sq_const hB (c := ‖B‖ + 2) (c' := 1) (by positivity) one_pos]
    at hrep
  have hle : ‖∫ s : ℝ, Complex.exp (verticalLine 1 s) • resolvent B (verticalLine 1 s) ^ 2‖ ≤
      ∫ s : ℝ, Real.exp 1 * M ^ 2 * (1 + s ^ 2)⁻¹ := by
    refine norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
      (Eventually.of_forall fun s ↦ ?_)
    rw [norm_smul, Complex.norm_exp, verticalLine_re, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_pow_le' _ two_pos).trans ?_) (Real.exp_pos 1).le
    simpa using norm_resolvent_verticalLine_sq_le hB one_pos s
  rw [← hrep, integral_const_mul, integral_univ_inv_one_add_sq, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity)] at hle
  have hpi := Real.pi_pos
  have : Real.pi * (2 * ‖exp B‖) ≤ Real.pi * (Real.exp 1 * M ^ 2) := by linarith
  have := le_of_mul_le_mul_left this hpi
  linarith

end Resolvent

end HilleYosida

end FastDynamo
