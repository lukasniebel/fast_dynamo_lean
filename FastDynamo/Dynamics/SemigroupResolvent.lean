/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Dynamics.SemigroupGenerator
public import FastDynamo.Operator.UnboundedResolvent
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# The resolvent of a semigroup generator as a Laplace transform

Engel–Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Theorem II.1.10: if a
`C₀`-semigroup satisfies `‖S(t)‖ ≤ M e^{wt}`, then every real `λ > w` lies in the resolvent set of
its generator, with

`R(λ, G) x = ∫₀^∞ e^{-λt} S(t) x dt`,  `‖R(λ, G)‖ ≤ M / (λ - w)`.

* `exists_isResolvent_generator`: this statement.
* `apply_resolvent`: a resolvent of the generator commutes with the semigroup.
* `LinearPMap.IsResolvent.exists_apply_eq`, `clm_generator_eq`: two criteria that identify the
  value of a generator at a given vector.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open Filter MeasureTheory Set Topology

universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Let `R` be a resolvent of `T` at `z`.  If every `h ∈ D(T)` with `T h - y = z (h - x)` equals
`x`, then `x ∈ D(T)` and `T x = y`: the vector `h = R (z x - y)` satisfies the equation. -/
theorem LinearPMap.IsResolvent.exists_apply_eq {T : X →ₗ.[ℂ] X} {z : ℂ} {R : X →L[ℂ] X}
    (hR : LinearPMap.IsResolvent T z R) {x y : X}
    (h : ∀ h : T.domain, T h - y = z • ((h : X) - x) → (h : X) = x) :
    ∃ hx : x ∈ T.domain, T ⟨x, hx⟩ = y := by
  obtain ⟨hmem, he⟩ := hR.1 (z • x - y)
  have h1 : T ⟨R (z • x - y), hmem⟩ - y = z • (R (z • x - y) - x) := by
    rw [smul_sub, show T ⟨R (z • x - y), hmem⟩ = z • R (z • x - y) - (z • x - y) by
      rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', he]]
    abel
  have h2 := h ⟨_, hmem⟩ h1
  refine ⟨h2 ▸ hmem, ?_⟩
  have h3 : (⟨x, h2 ▸ hmem⟩ : T.domain) = ⟨R (z • x - y), hmem⟩ := Subtype.ext h2.symm
  rw [h3]
  rw [show R (z • x - y) - x = 0 from sub_eq_zero.2 h2, smul_zero] at h1
  exact sub_eq_zero.1 h1

namespace StronglyContinuousSemigroup

variable (S : StronglyContinuousSemigroup X)

/-- If a bounded linear map `L` takes the orbit of `x ∈ D(G)` to a curve `f` with right derivative
`f'` at time zero, then `L (G x) = f'`. -/
theorem clm_generator_eq {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (L : X →L[ℂ] Y)
    (x : S.generator.domain) {f : ℝ → Y} {f' : Y} (hf : HasDerivWithinAt f f' (Ici 0) 0)
    (h : ∀ s : ℝ, 0 ≤ s → L (S (Real.toNNReal s) (x : X)) = f s) : L (S.generator x) = f' := by
  have h1 := S.hasDerivWithinAt_apply_Ici x le_rfl
  rw [Real.toNNReal_zero, S.apply_zero] at h1
  have h2 : HasDerivWithinAt (fun s : ℝ ↦ L (S (Real.toNNReal s) (x : X))) (L (S.generator x))
      (Ici 0) 0 := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 h1
  exact ((uniqueDiffOn_Ici (0 : ℝ)) 0 self_mem_Ici).eq_deriv _ h2
    (hf.congr (fun s hs ↦ h s hs) (h 0 le_rfl))

/-- A resolvent of the generator commutes with the semigroup. -/
theorem apply_resolvent {z : ℂ} {R : X →L[ℂ] X} (hR : LinearPMap.IsResolvent S.generator z R)
    (t : NNReal) (x : X) : R (S t x) = S t (R x) := by
  obtain ⟨hmem, hx⟩ := hR.1 x
  obtain ⟨hmem', hG⟩ := S.apply_mem_generator_domain t ⟨R x, hmem⟩
  have h := hR.2 ⟨S t (R x), hmem'⟩
  rwa [hG, ← map_smul, ← map_sub, hx] at h

section Laplace

variable {S} {M w lam : ℝ} (hS : ∀ t : NNReal, ‖S t‖ ≤ M * Real.exp (w * t)) (hw : w < lam)

include hS in
/-- The integrand of the Laplace transform is bounded by `M ‖x‖ e^{-(λ-w)t}`. -/
theorem norm_exp_smul_apply_le (x : X) {t : ℝ} (ht : 0 ≤ t) :
    ‖Real.exp (-lam * t) • S (Real.toNNReal t) x‖ ≤ M * ‖x‖ * Real.exp (-(lam - w) * t) := by
  have h := (S (Real.toNNReal t)).le_of_opNorm_le (hS _) x
  rw [Real.coe_toNNReal _ ht] at h
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-lam * t) * ‖S (Real.toNNReal t) x‖
      ≤ Real.exp (-lam * t) * (M * Real.exp (w * t) * ‖x‖) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = M * ‖x‖ * (Real.exp (-lam * t) * Real.exp (w * t)) := by ring
    _ = M * ‖x‖ * Real.exp (-(lam - w) * t) := by rw [← Real.exp_add]; ring_nf

/-- The integrand of the Laplace transform is continuous. -/
theorem continuous_exp_smul_apply (S : StronglyContinuousSemigroup X) (lam : ℝ) (x : X) :
    Continuous fun t : ℝ ↦ Real.exp (-lam * t) • S (Real.toNNReal t) x :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
    ((S.orbit_continuous x).comp continuous_real_toNNReal)

include hS hw in
/-- The integrand of the Laplace transform is integrable on `(0, ∞)`. -/
theorem integrableOn_exp_smul_apply (x : X) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) • S (Real.toNNReal t) x) (Ioi 0) := by
  refine Integrable.mono' (((exp_neg_integrableOn_Ioi 0 (sub_pos.2 hw)).const_mul (M * ‖x‖)))
    (continuous_exp_smul_apply S lam x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_exp_smul_apply_le hS x (le_of_lt ht)

/-- **The resolvent as a Laplace transform** (Engel–Nagel, Theorem II.1.10).  If
`‖S(t)‖ ≤ M e^{wt}` for all `t ≥ 0` and `λ > w`, the generator has a resolvent at `λ`, of norm at
most `M / (λ - w)`. -/
theorem exists_isResolvent_generator [CompleteSpace X]
    (hS : ∀ t : NNReal, ‖S t‖ ≤ M * Real.exp (w * t)) (hw : w < lam) :
    ∃ R : X →L[ℂ] X, LinearPMap.IsResolvent S.generator lam R ∧ ‖R‖ ≤ M / (lam - w) := by
  have hM : 0 ≤ M := by simpa using (norm_nonneg _).trans (hS 0)
  have hlw : 0 < lam - w := sub_pos.2 hw
  have hint := integrableOn_exp_smul_apply hS hw
  have hbound : ∀ x : X, ‖∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) • S (Real.toNNReal t) x‖ ≤
      M / (lam - w) * ‖x‖ := by
    intro x
    refine (norm_integral_le_of_norm_le ((exp_neg_integrableOn_Ioi 0 hlw).const_mul (M * ‖x‖))
      ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact norm_exp_smul_apply_le hS x (le_of_lt ht)
    · rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
      rw [mul_zero, Real.exp_zero]
      field_simp
  let R : X →L[ℂ] X := LinearMap.mkContinuous
    { toFun := fun x ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) • S (Real.toNNReal t) x
      map_add' := fun x y ↦ by
        rw [← integral_add (hint x) (hint y)]
        simp only [map_add, smul_add]
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, ← integral_smul]
        simp only [map_smul, smul_comm c] } _ hbound
  have hR : ∀ x, R x = ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) • S (Real.toNNReal t) x :=
    fun x ↦ rfl
  refine ⟨R, ⟨fun x ↦ ?_, fun y ↦ ?_⟩, LinearMap.mkContinuous_norm_le _ (by positivity) _⟩
  · -- the difference quotient of `R x` converges to `λ R x - x`
    set f : ℝ → X := fun t ↦ Real.exp (-lam * t) • S (Real.toNNReal t) x with hf
    have hfc : Continuous f := continuous_exp_smul_apply S lam x
    have hshift : ∀ h : ℝ, 0 < h →
        S (Real.toNNReal h) (R x) = Real.exp (lam * h) • (R x - ∫ t in (0 : ℝ)..h, f t) := by
      intro h hh
      have h1 : S (Real.toNNReal h) (R x) = ∫ t in Ioi (0 : ℝ), Real.exp (lam * h) • f (t + h) := by
        rw [hR, ← ContinuousLinearMap.integral_comp_comm _ (hint x)]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
        simp only [hf]
        rw [ContinuousLinearMap.map_smul_of_tower, smul_smul, ← Real.exp_add, ← S.apply_add,
          Real.toNNReal_add ht0 hh.le, add_comm (Real.toNNReal h)]
        congr 2
        ring
      have h2 : ∫ t in Ioi (0 : ℝ), f (t + h) = R x - ∫ t in (0 : ℝ)..h, f t := by
        have he := (measurePreserving_add_right volume h).setIntegral_preimage_emb
          (measurableEmbedding_addRight h) f (Ioi h)
        rw [preimage_add_const_Ioi, sub_self] at he
        rw [he, hR, eq_sub_iff_add_eq, add_comm]
        exact intervalIntegral.integral_interval_add_Ioi (hint x) ((hint x).mono_set
          (Ioi_subset_Ioi hh.le))
      rw [h1, integral_smul, h2]
    have hlim : Tendsto (S.diffQuotient (R x)) (𝓝[>] (0 : ℝ)) (𝓝 ((lam : ℂ) • R x - x)) := by
      have hF : HasDerivAt (fun h : ℝ ↦ Real.exp (lam * h) • (R x - ∫ t in (0 : ℝ)..h, f t))
          (lam • R x - x) 0 := by
        have e1 : HasDerivAt (fun h : ℝ ↦ Real.exp (lam * h)) (Real.exp (lam * 0) * (lam * 1)) 0 :=
          ((hasDerivAt_id (0 : ℝ)).const_mul lam).exp
        have e2 : HasDerivAt (fun h : ℝ ↦ R x - ∫ t in (0 : ℝ)..h, f t) (-(f 0)) 0 :=
          (hfc.integral_hasStrictDerivAt 0 0).hasDerivAt.const_sub _
        have hf0 : f 0 = x := by simp [hf]
        rw [hf0] at e2
        refine (e1.fun_smul e2).congr_deriv ?_
        simp only [mul_zero, Real.exp_zero, one_smul, intervalIntegral.integral_same, sub_zero,
          mul_one, one_mul]
        abel
      have hs := hF.tendsto_slope_zero_right
      refine hs.congr' ?_ |>.trans (by rw [Complex.coe_smul])
      filter_upwards [self_mem_nhdsWithin] with h hh
      rw [diffQuotient, hshift h hh, ← Complex.ofReal_inv, Complex.coe_smul]
      simp
    have hmem : R x ∈ S.generator.domain := ⟨_, hlim⟩
    exact ⟨hmem, by rw [(S.generator_eq_iff ⟨R x, hmem⟩ _).2 hlim, sub_sub_cancel]⟩
  · -- `e^{-λt} S(t) y` has derivative `-e^{-λt} S(t) (λ y - G y)`
    have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt
        (fun t : ℝ ↦ Real.exp (-lam * t) • S (Real.toNNReal t) (y : X))
        (-(Real.exp (-lam * t) • S (Real.toNNReal t) ((lam : ℂ) • (y : X) - S.generator y))) t := by
      intro t ht
      have e1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t)) (Real.exp (-lam * t) * (-lam * 1)) t :=
        ((hasDerivAt_id t).const_mul (-lam)).exp
      have e2 := (S.hasDerivWithinAt_apply y (le_of_lt ht)).hasDerivAt (Ici_mem_nhds ht)
      have e3 := e1.smul e2
      convert e3 using 1
      rw [map_sub, map_smul, Complex.coe_smul]
      module
    have hzero : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t) • S (Real.toNNReal t) (y : X)) atTop
        (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t ↦ M * ‖(y : X)‖ * Real.exp (-(lam - w) * t)) ?_ ?_
      · filter_upwards [eventually_ge_atTop 0] with t ht
        exact norm_exp_smul_apply_le hS _ ht
      · have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-(lam - w) * t)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
        simpa using h1.const_mul (M * ‖(y : X)‖)
    have h := integral_Ioi_of_hasDerivAt_of_tendsto
      (continuous_exp_smul_apply S lam (y : X)).continuousWithinAt hderiv
      (hint ((lam : ℂ) • (y : X) - S.generator y)).neg hzero
    rw [integral_neg, mul_zero, Real.exp_zero, one_smul, Real.toNNReal_zero, S.apply_zero,
      zero_sub, neg_inj] at h
    rw [hR]
    exact h

/-- If `‖S(t)‖ ≤ M e^{wt}`, the generator has resolvents at arbitrarily large real points. -/
theorem exists_isResolvent_generator_gt [CompleteSpace X]
    (hS : ∀ t : NNReal, ‖S t‖ ≤ M * Real.exp (w * t)) (K : ℝ) :
    ∃ lam : ℝ, K < lam ∧ ∃ R : X →L[ℂ] X, LinearPMap.IsResolvent S.generator lam R :=
  let ⟨R, hR, _⟩ := exists_isResolvent_generator hS
    ((le_max_right K w).trans_lt (lt_add_one (max K w)))
  ⟨max K w + 1, (le_max_left K w).trans_lt (lt_add_one _), R, hR⟩

end Laplace

end StronglyContinuousSemigroup

end

end FastDynamo
