/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Dynamics.HilleYosida.OperatorExp
public import FastDynamo.Operator.StrongHolomorphy
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Strong limits of exponentials of commuting bounded operators at complex times

Let `B s`, `s ∈ ℝ`, be bounded operators on a complex Banach space that commute with each other
for `s ≥ N`, let `S ⊆ ℂ` be a convex cone of complex times, and suppose

* `‖exp (w B s)‖ ≤ K` for every `s ≥ N` and `w ∈ S`;
* `B s (ι d) → a d` as `s → ∞`, for every `d` in a set `D` with a dense image `ι`.

Then `exp (w B s) x` converges as `s → ∞`, for every vector `x`, uniformly in `w` on the bounded
parts of `S`.  The limit `strongExpLimit B w` is bounded by `K`, obeys the semigroup law on `S`,
is strongly continuous on `S`, is holomorphic in the operator norm on open subsets of `S`, and
satisfies `strongExpLimit B t (ι d) - ι d = ∫₀ᵗ strongExpLimit B u (a d) du` for real `t ≥ 0`.

This is the convergence half of the Hille–Yosida approximation scheme (Engel–Nagel, Theorem
II.3.5) at complex times; `FastDynamo.Dynamics.HilleYosida.SectorialGeneration` applies it to the
Yosida approximants of a sectorial operator.

`norm_exp_apply_sub_exp_apply_le` is the Cauchy estimate for two commuting exponentials.
-/

@[expose] public section

namespace FastDynamo

open Filter Topology NormedSpace MeasureTheory

universe u v

section Exponential

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/--
**Cauchy estimate for two commuting exponentials.**  If `B` and `C` commute and
`‖exp (u B)‖, ‖exp (u C)‖ ≤ K` for `u ∈ [0, 1]`, then
`‖exp B x - exp C x‖ ≤ K² ‖B x - C x‖`.

The interpolation `u ↦ exp ((1 - u) C) (exp (u B) x)` joins `exp C x` to `exp B x`; its
derivative (`HilleYosida.hasDerivAt_conjugate`) is `exp ((1 - u) C) (exp (u B) (B x - C x))`
once `C` has been moved across `exp (u B)`, and the mean value inequality on `[0, 1]`
gives the claim.  This is the complex-time form of `norm_approx_sub_approx_le`.
-/
theorem norm_exp_apply_sub_exp_apply_le {B C : X →L[ℂ] X} (hc : Commute B C) {K : ℝ}
    (hB : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖exp (u • B)‖ ≤ K)
    (hC : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖exp (u • C)‖ ≤ K) (x : X) :
    ‖exp B x - exp C x‖ ≤ K ^ 2 * ‖B x - C x‖ := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  have hbound : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖-(exp ((1 - u) • C) (C (exp (u • B) x))) + exp ((1 - u) • C) (exp (u • B) (B x))‖
        ≤ K ^ 2 * ‖B x - C x‖ := by
    rintro u ⟨hu0, hu1⟩
    have hcomm : exp (u • B) (C x) = C (exp (u • B) x) := by
      simpa [ContinuousLinearMap.mul_apply'] using
        DFunLike.congr_fun (HilleYosida.exp_commute hc u) x
    have hrw : -(exp ((1 - u) • C) (C (exp (u • B) x))) + exp ((1 - u) • C) (exp (u • B) (B x))
        = exp ((1 - u) • C) (exp (u • B) (B x - C x)) := by
      simp only [map_sub, hcomm]
      abel
    rw [hrw]
    calc ‖exp ((1 - u) • C) (exp (u • B) (B x - C x))‖
        ≤ K * ‖exp (u • B) (B x - C x)‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
            (hC (1 - u) ⟨by linarith, by linarith⟩) (norm_nonneg _))
      _ ≤ K * (K * ‖B x - C x‖) := mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
            (hB u ⟨hu0, hu1⟩) (norm_nonneg _))) hK
      _ = K ^ 2 * ‖B x - C x‖ := by ring
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℝ ↦ HilleYosida.expR C (1 - u) (exp (u • B) x))
    (fun u _ ↦ (HilleYosida.hasDerivAt_conjugate B C 1 x u).hasDerivWithinAt)
    hbound (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one)
  simpa [HilleYosida.expR] using h

end Exponential

section Limit

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

open scoped Classical in
/-- The strong limit of `exp (z B s)` as `s → ∞` where it exists for every vector (a bounded
operator by the Banach–Steinhaus theorem, `continuousLinearMapOfTendsto`), and `0` otherwise. -/
noncomputable def strongExpLimit (B : ℝ → X →L[ℂ] X) (z : ℂ) : X →L[ℂ] X :=
  if h : ∀ x : X, ∃ y, Tendsto (fun s : ℝ ↦ exp (z • B s) x) atTop (𝓝 y) then
    continuousLinearMapOfTendsto (fun s : ℝ ↦ exp (z • B s))
      (tendsto_pi_nhds.mpr fun x ↦ (h x).choose_spec)
  else 0

/-- Where `exp (z B s)` converges strongly, `strongExpLimit` is the limit. -/
theorem tendsto_strongExpLimit_of_forall {B : ℝ → X →L[ℂ] X} {z : ℂ}
    (h : ∀ x : X, ∃ y, Tendsto (fun s : ℝ ↦ exp (z • B s) x) atTop (𝓝 y)) (x : X) :
    Tendsto (fun s : ℝ ↦ exp (z • B s) x) atTop (𝓝 (strongExpLimit B z x)) := by
  rw [strongExpLimit, dite_eq_left h]
  exact (h x).choose_spec

/-- A bounded-time cone approximation scheme: commuting bounded operators `B s`, `s ≥ N`, whose
exponentials are bounded by `K` at the complex times of the cone `S`, and which converge strongly
on the dense range of `ι` to `a`. -/
structure ExponentialScheme {D : Type v} (B : ℝ → X →L[ℂ] X) (S : Set ℂ) (K N : ℝ)
    (ι a : D → X) : Prop where
  /-- The operators commute. -/
  commute : ∀ r s : ℝ, N ≤ r → N ≤ s → Commute (B r) (B s)
  /-- The exponentials are bounded on the cone. -/
  norm_exp_le : ∀ s : ℝ, N ≤ s → ∀ w ∈ S, ‖exp (w • B s)‖ ≤ K
  /-- The operators converge on the range of `ι`. -/
  tendsto : ∀ d : D, Tendsto (fun s : ℝ ↦ B s (ι d)) atTop (𝓝 (a d))
  /-- The range of `ι` is dense. -/
  dense : DenseRange ι
  /-- `S` is stable under multiplication by nonnegative reals. -/
  smul_mem : ∀ w ∈ S, ∀ u : ℝ, 0 ≤ u → (u : ℂ) * w ∈ S
  /-- `S` is stable under addition. -/
  add_mem : ∀ z ∈ S, ∀ w ∈ S, z + w ∈ S

namespace ExponentialScheme

variable {D : Type v} {B : ℝ → X →L[ℂ] X} {S : Set ℂ} {K N : ℝ} {ι a : D → X}
  (h : ExponentialScheme B S K N ι a)

include h

omit [CompleteSpace X] in
/-- The exponentials `exp (u w B s)`, `u ∈ [0, 1]`, are bounded by `K`. -/
theorem norm_exp_smul_le {s : ℝ} (hs : N ≤ s) {w : ℂ} (hw : w ∈ S) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : ‖exp (u • (w • B s))‖ ≤ K := by
  rw [← smul_assoc, Complex.real_smul]
  exact h.norm_exp_le s hs _ (h.smul_mem w hw u hu.1)

/-- **Cauchy estimate**: `‖exp (w B r) x - exp (w B s) x‖ ≤ K² ‖w‖ ‖B r x - B s x‖` on the
cone. -/
theorem norm_exp_sub_le {r s : ℝ} (hr : N ≤ r) (hs : N ≤ s) {w : ℂ} (hw : w ∈ S) (x : X) :
    ‖exp (w • B r) x - exp (w • B s) x‖ ≤ K ^ 2 * (‖w‖ * ‖B r x - B s x‖) := by
  have hcomm : Commute (w • B r) (w • B s) := ((h.commute r s hr hs).smul_left w).smul_right w
  have h' := norm_exp_apply_sub_exp_apply_le hcomm
    (fun u hu ↦ h.norm_exp_smul_le hr hw hu) (fun u hu ↦ h.norm_exp_smul_le hs hw hu) x
  rwa [smul_apply, smul_apply, ← smul_sub, norm_smul] at h'

/-- **Uniform Cauchy property.**  For every vector `x` the maps `w ↦ exp (w B s) x` are uniformly
Cauchy as `s → ∞` on each bounded part of the cone.  For `x = ι d` this is `norm_exp_sub_le` and
the convergence of `B s (ι d)`; a general `x` is approximated by some `ι d`. -/
theorem uniformCauchySeqOn (x : X) (R : ℝ) :
    UniformCauchySeqOn (fun (s : ℝ) (w : ℂ) ↦ exp (w • B s) x) atTop
      (S ∩ Metric.closedBall 0 R) := by
  intro U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.mp hU
  set R' := max R 0
  have hR' : 0 ≤ R' := le_max_right _ _
  set K' := max K 1
  have hK' : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hwR : ∀ w ∈ S ∩ Metric.closedBall 0 R, ‖w‖ ≤ R' := fun w hw ↦
    (mem_closedBall_zero_iff.mp hw.2).trans (le_max_left _ _)
  obtain ⟨d, hd⟩ := h.dense.exists_dist_lt x (show 0 < ε / (4 * K') by positivity)
  set η := ε / (4 * (R' * K' ^ 2 + 1))
  have hη : 0 < η := by positivity
  have hηε : η * (4 * (R' * K' ^ 2 + 1)) = ε := by
    simp only [η]
    field_simp
  have hKε : K' * (ε / (4 * K')) = ε / 4 := by
    field_simp
  obtain ⟨N', hN'⟩ := Metric.tendsto_atTop.mp (h.tendsto d) η hη
  filter_upwards [(eventually_ge_atTop (max N N')).prod_mk (eventually_ge_atTop (max N N'))]
    with ⟨r, s⟩ ⟨hr, hs⟩ w hw
  apply hεU
  have hNr : N ≤ r := (le_max_left _ _).trans hr
  have hNs : N ≤ s := (le_max_left _ _).trans hs
  have hEr : ‖exp (w • B r)‖ ≤ K' := (h.norm_exp_le r hNr w hw.1).trans (le_max_left _ _)
  have hEs : ‖exp (w • B s)‖ ≤ K' := (h.norm_exp_le s hNs w hw.1).trans (le_max_left _ _)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (h.norm_exp_le r hNr w hw.1)
  have hdr := hN' r ((le_max_right _ _).trans hr)
  have hds := hN' s ((le_max_right _ _).trans hs)
  rw [dist_eq_norm] at hdr hds hd
  have hdiff : ‖B r (ι d) - B s (ι d)‖ < 2 * η := by
    have := norm_sub_le_norm_sub_add_norm_sub (B r (ι d)) (a d) (B s (ι d))
    rw [norm_sub_rev (a d)] at this
    linarith
  have hmid : ‖exp (w • B r) (ι d) - exp (w • B s) (ι d)‖ ≤ K' ^ 2 * (R' * (2 * η)) := by
    refine (h.norm_exp_sub_le hNr hNs hw.1 (ι d)).trans ?_
    gcongr
    · exact le_max_left _ _
    · exact hwR w hw
  have h1 : ‖exp (w • B r) (x - ι d)‖ ≤ K' * ‖x - ι d‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hEr (norm_nonneg _))
  have h3 : ‖exp (w • B s) (x - ι d)‖ ≤ K' * ‖x - ι d‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hEs (norm_nonneg _))
  have hsplit : exp (w • B r) x - exp (w • B s) x
      = exp (w • B r) (x - ι d) + (exp (w • B r) (ι d) - exp (w • B s) (ι d))
        - exp (w • B s) (x - ι d) := by
    simp only [map_sub]
    abel
  rw [dist_eq_norm, hsplit]
  have hxd : K' * ‖x - ι d‖ < ε / 4 := by
    rw [← hKε]
    exact mul_lt_mul_of_pos_left hd hK'
  have hfin : K' ^ 2 * (R' * (2 * η)) ≤ ε / 2 := by
    have : K' ^ 2 * (R' * (2 * η)) * 2 ≤ η * (4 * (R' * K' ^ 2 + 1)) := by nlinarith
    linarith
  calc ‖exp (w • B r) (x - ι d) + (exp (w • B r) (ι d) - exp (w • B s) (ι d))
        - exp (w • B s) (x - ι d)‖
      ≤ ‖exp (w • B r) (x - ι d)‖ + ‖exp (w • B r) (ι d) - exp (w • B s) (ι d)‖
        + ‖exp (w • B s) (x - ι d)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < ε := by linarith

/-- On the cone the exponentials converge strongly to `strongExpLimit`. -/
theorem tendsto_strongExpLimit {w : ℂ} (hw : w ∈ S) (x : X) :
    Tendsto (fun s : ℝ ↦ exp (w • B s) x) atTop (𝓝 (strongExpLimit B w x)) := by
  refine tendsto_strongExpLimit_of_forall (fun y ↦ ?_) x
  exact cauchySeq_tendsto_of_complete
    ((h.uniformCauchySeqOn y ‖w‖).cauchySeq ⟨hw, mem_closedBall_zero_iff.mpr le_rfl⟩)

/-- The convergence is locally uniform on the cone. -/
theorem tendstoLocallyUniformlyOn (x : X) :
    TendstoLocallyUniformlyOn (fun (s : ℝ) (w : ℂ) ↦ exp (w • B s) x)
      (fun w ↦ strongExpLimit B w x) atTop S := by
  intro U hU z _
  refine ⟨S ∩ Metric.closedBall 0 (‖z‖ + 1),
    inter_mem_nhdsWithin _ (Metric.closedBall_mem_nhds_of_mem (by simp)), ?_⟩
  exact UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto (h.uniformCauchySeqOn x (‖z‖ + 1))
    (fun w hw ↦ h.tendsto_strongExpLimit hw.1 x) U hU

/-- On the cone `‖strongExpLimit B w‖ ≤ K`. -/
theorem norm_strongExpLimit_le {w : ℂ} (hw : w ∈ S) : ‖strongExpLimit B w‖ ≤ K := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (h.norm_exp_le N le_rfl w hw)
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun x ↦ ?_
  refine le_of_tendsto (h.tendsto_strongExpLimit hw x).norm ?_
  filter_upwards [eventually_ge_atTop N] with s hs
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (h.norm_exp_le s hs w hw) (norm_nonneg _))

omit h in
/-- At time `0` the limit is the identity. -/
theorem strongExpLimit_zero (B : ℝ → X →L[ℂ] X) :
    strongExpLimit B 0 = ContinuousLinearMap.id ℂ X := by
  ext x
  have hc : ∀ y : X, Tendsto (fun s : ℝ ↦ exp ((0 : ℂ) • B s) y) atTop (𝓝 y) := fun y ↦ by
    simp
  exact tendsto_nhds_unique (tendsto_strongExpLimit_of_forall (fun y ↦ ⟨y, hc y⟩) x) (hc x)

/-- The semigroup law on the cone. -/
theorem strongExpLimit_add {z w : ℂ} (hz : z ∈ S) (hw : w ∈ S) :
    strongExpLimit B (z + w) = (strongExpLimit B z).comp (strongExpLimit B w) := by
  let +nondep : NormedAlgebra ℚ (X →L[ℂ] X) := .restrictScalars ℚ ℂ (X →L[ℂ] X)
  ext x
  refine tendsto_nhds_unique (h.tendsto_strongExpLimit (h.add_mem z hz w hw) x) ?_
  have hsplit : ∀ s : ℝ, exp ((z + w) • B s) x
      = exp (z • B s) (exp (w • B s) x - strongExpLimit B w x)
        + exp (z • B s) (strongExpLimit B w x) := by
    intro s
    rw [add_smul, exp_add_of_commute (((Commute.refl _).smul_left z).smul_right w),
      ← map_add, sub_add_cancel, mul_apply_eq_comp]
  have h1 : Tendsto (fun s : ℝ ↦
      exp (z • B s) (exp (w • B s) x - strongExpLimit B w x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun s : ℝ ↦
      K * ‖exp (w • B s) x - strongExpLimit B w x‖) ?_ ?_
    · filter_upwards [eventually_ge_atTop N] with s hs
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (h.norm_exp_le s hs z hz) (norm_nonneg _))
    · have h' := ((h.tendsto_strongExpLimit hw x).sub_const (strongExpLimit B w x)).norm
      simp only [sub_self, norm_zero] at h'
      simpa using h'.const_mul K
  have h2 := h.tendsto_strongExpLimit hz (strongExpLimit B w x)
  have h3 := h1.add h2
  rw [zero_add] at h3
  simpa only [hsplit, ContinuousLinearMap.comp_apply] using h3

omit h in
/-- The orbits of the exponential of a bounded operator are entire. -/
theorem differentiable_exp_smul_apply (C : X →L[ℂ] X) (x : X) :
    Differentiable ℂ fun w : ℂ ↦ exp (w • C) x := fun w ↦
  (ContinuousLinearMap.apply ℂ X x).differentiableAt.comp w
    (hasStrictDerivAt_exp_smul_const (𝕂 := ℂ) C w).hasDerivAt.differentiableAt

/-- The orbits of the limit are continuous on the cone. -/
theorem continuousOn_strongExpLimit (x : X) :
    ContinuousOn (fun w ↦ strongExpLimit B w x) S :=
  (h.tendstoLocallyUniformlyOn x).continuousOn
    (Frequently.of_forall fun s ↦ (differentiable_exp_smul_apply (B s) x).continuous.continuousOn)

/-- The limit is holomorphic in the operator norm on open subsets of the cone. -/
theorem differentiableOn_strongExpLimit {U : Set ℂ} (hU : IsOpen U) (hUS : U ⊆ S) :
    DifferentiableOn ℂ (strongExpLimit B) U := by
  refine differentiableOn_of_forall_apply hU (fun x ↦ ?_) fun z hz ↦ ⟨K, ?_⟩
  · exact ((h.tendstoLocallyUniformlyOn x).mono hUS).differentiableOn
      (Eventually.of_forall fun s ↦ (differentiable_exp_smul_apply (B s) x).differentiableOn) hU
  · filter_upwards [hU.mem_nhds hz] with w hw
    exact h.norm_strongExpLimit_le (hUS hw)

/-- **The integrated Cauchy problem**: for real `t ≥ 0`,
`strongExpLimit B t (ι d) - ι d = ∫₀ᵗ strongExpLimit B u (a d) du`. -/
theorem strongExpLimit_sub_eq_integral (hreal : ∀ t : ℝ, 0 ≤ t → (t : ℂ) ∈ S) (d : D)
    {t : ℝ} (ht : 0 ≤ t) :
    strongExpLimit B t (ι d) - ι d = ∫ u in (0 : ℝ)..t, strongExpLimit B u (a d) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (h.norm_exp_le N le_rfl _ (hreal 0 le_rfl))
  have hleft : Tendsto (fun s : ℝ ↦ exp ((t : ℂ) • B s) (ι d) - ι d) atTop
      (𝓝 (strongExpLimit B t (ι d) - ι d)) :=
    (h.tendsto_strongExpLimit (hreal t ht) (ι d)).sub_const _
  have hftc : ∀ s : ℝ, exp ((t : ℂ) • B s) (ι d) - ι d =
      ∫ u in (0 : ℝ)..t, exp ((u : ℂ) • B s) (B s (ι d)) := by
    intro s
    have hcont : Continuous fun u : ℝ ↦ exp ((u : ℂ) • B s) (B s (ι d)) :=
      (differentiable_exp_smul_apply (B s) (B s (ι d))).continuous.comp Complex.continuous_ofReal
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ exp ((u : ℂ) • B s) (ι d)) (fun u _ ↦ ?_) (hcont.intervalIntegrable _ _)]
    · simp
    · simpa only [Complex.coe_smul] using HilleYosida.hasDerivAt_exp_apply (B s) u (ι d)
  refine tendsto_nhds_unique hleft ?_
  simp only [hftc]
  obtain ⟨N', hN'⟩ := Metric.tendsto_atTop.mp (h.tendsto d) 1 one_pos
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ K * (‖a d‖ + 1)) ?_ ?_ intervalIntegrable_const ?_
  · refine Eventually.of_forall fun s ↦ Continuous.aestronglyMeasurable ?_
    exact (differentiable_exp_smul_apply (B s) (B s (ι d))).continuous.comp
      Complex.continuous_ofReal
  · filter_upwards [eventually_ge_atTop (max N N')] with s hs
    refine Eventually.of_forall fun u hu ↦ ?_
    rw [Set.uIoc_of_le ht] at hu
    have h1 := hN' s ((le_max_right _ _).trans hs)
    rw [dist_eq_norm] at h1
    have h2 : ‖B s (ι d)‖ ≤ ‖a d‖ + 1 := by
      have := norm_le_norm_add_norm_sub' (B s (ι d)) (a d)
      linarith
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (h.norm_exp_le s ((le_max_left _ _).trans hs) _ (hreal u hu.1.le)) h2
        (norm_nonneg _) hK)
  · refine Eventually.of_forall fun u hu ↦ ?_
    rw [Set.uIoc_of_le ht] at hu
    have hu0 := hreal u hu.1.le
    have h1 : Tendsto (fun s : ℝ ↦ exp ((u : ℂ) • B s) (B s (ι d) - a d)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun s : ℝ ↦ K * ‖B s (ι d) - a d‖) ?_ ?_
      · filter_upwards [eventually_ge_atTop N] with s hs
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (h.norm_exp_le s hs _ hu0) (norm_nonneg _))
      · have h' := ((h.tendsto d).sub_const (a d)).norm
        simp only [sub_self, norm_zero] at h'
        simpa using h'.const_mul K
    have h2 := h1.add (h.tendsto_strongExpLimit hu0 (a d))
    rw [zero_add] at h2
    refine h2.congr fun s ↦ ?_
    rw [← map_add, sub_add_cancel]

/-- The orbit of `ι d` under the limit has right derivative `a d` at time `0`. -/
theorem hasDerivWithinAt_strongExpLimit_zero (hreal : ∀ t : ℝ, 0 ≤ t → (t : ℂ) ∈ S) (d : D) :
    HasDerivWithinAt (fun t : ℝ ↦ strongExpLimit B t (ι d)) (a d) (Set.Ici 0) 0 := by
  have hcont : ContinuousOn (fun u : ℝ ↦ strongExpLimit B u (a d)) (Set.Ici 0) :=
    (h.continuousOn_strongExpLimit (a d)).comp Complex.continuous_ofReal.continuousOn
      fun u hu ↦ hreal u hu
  have h1 : HasDerivWithinAt (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, strongExpLimit B u (a d))
      (strongExpLimit B ((0 : ℝ) : ℂ) (a d)) (Set.Ici 0) 0 := by
    refine intervalIntegral.integral_hasDerivWithinAt_right (by simp) ?_
      ((hcont 0 Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self)
    exact ⟨Set.Ioi 0, self_mem_nhdsWithin,
      (hcont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
  rw [Complex.ofReal_zero, strongExpLimit_zero] at h1
  refine (h1.const_add (ι d)).congr (fun t ht ↦ ?_) ?_
  · rw [← h.strongExpLimit_sub_eq_integral hreal d ht]
    abel
  · simp [strongExpLimit_zero]

end ExponentialScheme

end Limit

end FastDynamo
