/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Analysis.LiteralThreeTorus
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Pointwise representatives of continuous curves in `L²`

The proof of `cor:ideal-growth` reads a solution `W ∈ C([-T, T]; L²)` of the ideal induction
equation pointwise, as a function `W(s, x)`, and integrates it in the time along characteristics.
This module supplies the two facts of measure theory behind that reading:

* `exists_measurable_uncurry_of_continuousOn` — a curve `W` continuous on `[a, b]` with values in
  `Lᵖ` has a jointly measurable representative `w(s, x)`, with `w(s, ·) = W(s)` almost everywhere
  for **every** `s ∈ [a, b]`;
* `intervalIntegral_literalC3L2_coe_ae` — the `L²`-valued integral of a curve in `L²(T³; ℂ³)` is
  almost everywhere the pointwise integral of a jointly measurable representative.
-/

@[expose] public section

namespace FastDynamo

open MeasureTheory Filter Set
open scoped ENNReal Topology NNReal Interval

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E]

/-- **A uniformly continuous curve in `Lᵖ` has a jointly measurable representative**: the curve is
the uniform limit, at a geometric rate, of its values on finer and finer grids, and such a
sequence converges almost everywhere at every fixed time. -/
theorem exists_measurable_uncurry_of_uniformContinuous {q : ℝ≥0∞}
    [Fact (1 ≤ q)] {W : ℝ → Lp E q μ} (hW : UniformContinuous W) :
    ∃ w : ℝ → X → E, Measurable (Function.uncurry w) ∧ ∀ s, w s =ᵐ[μ] W s := by
  -- grids on which `W` varies by less than `2⁻ⁿ / 2`
  have hδ : ∀ n : ℕ, ∃ δ > 0, ∀ s s' : ℝ, dist s s' < δ → dist (W s) (W s') < (1 / 2) ^ n / 2 :=
    fun n ↦ by
      obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 hW ((1 / 2) ^ n / 2) (by positivity)
      exact ⟨δ, hδ, fun s s' hs ↦ h hs⟩
  choose δ hδ0 hδ using hδ
  set g : ℕ → ℝ → ℤ := fun n s ↦ ⌊s / δ n⌋
  set f : ℕ → ℝ × X → E := fun n z ↦ (W (δ n * g n z.1) : X → E) z.2 with hf
  have hfloor : Measurable (Int.floor : ℝ → ℤ) := measurable_to_countable' fun k ↦ by
    rw [Int.preimage_floor_singleton]
    exact measurableSet_Ico
  have hfm : ∀ n, Measurable (f n) := fun n ↦ by
    have h1 : Measurable fun z : X × ℤ ↦ (W (δ n * z.2) : X → E) z.1 := by
      exact measurable_from_prod_countable_left fun k ↦
        (Lp.stronglyMeasurable (W (δ n * k))).measurable
    exact h1.comp (measurable_snd.prodMk
      (hfloor.comp (measurable_fst.div_const (δ n))))
  have hclose : ∀ n s, dist (W (δ n * g n s)) (W s) < (1 / 2) ^ n / 2 := fun n s ↦ by
    refine hδ n _ _ ?_
    have h0 := hδ0 n
    have h1 := Int.floor_le (s / δ n)
    have h2 := Int.lt_floor_add_one (s / δ n)
    rw [le_div_iff₀ h0] at h1
    rw [div_lt_iff₀ h0] at h2
    rw [dist_comm, Real.dist_eq, abs_of_nonneg] <;> simp only [g] <;> nlinarith
  refine ⟨fun s x ↦ limUnder atTop fun n ↦ f n (s, x),
    (StronglyMeasurable.limUnder (l := atTop) fun n ↦ (hfm n).stronglyMeasurable).measurable,
    fun s ↦ ?_⟩
  -- at a fixed `s` the sequence converges almost everywhere, and its limit is `W s`
  have hB : (∑' n : ℕ, ENNReal.ofReal ((1 / 2) ^ n)) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  have hcau : ∀ N n m : ℕ, N ≤ n → N ≤ m →
      eLpNorm ((W (δ n * g n s) : X → E) - (W (δ m * g m s) : X → E)) q μ <
        ENNReal.ofReal ((1 / 2) ^ N) := fun N n m hn hm ↦ by
    rw [← Lp.edist_def, edist_dist]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    have hmono : ∀ k, N ≤ k → ((1 : ℝ) / 2) ^ k ≤ (1 / 2) ^ N := fun k hk ↦
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have h1 := hclose n s
    have h2 := hclose m s
    have h3 := dist_triangle_right (W (δ n * g n s)) (W (δ m * g m s)) (W s)
    linarith [hmono n hn, hmono m hm]
  have hae := Lp.ae_tendsto_of_cauchy_eLpNorm
    (fun n ↦ (Lp.aestronglyMeasurable (W (δ n * g n s)))) Fact.out hB hcau
  have hlim : Tendsto (fun n ↦ W (δ n * g n s)) atTop (𝓝 (W s)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hclose n s).le) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 : ℝ) / 2) (by norm_num)
      (by norm_num)).div_const 2
  obtain ⟨ns, hns, hsub⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [hae, hsub] with x ⟨l, hl⟩ h2
  have : l = (W s : X → E) x := tendsto_nhds_unique (hl.comp hns.tendsto_atTop) h2
  rw [← this]
  exact hl.limUnder_eq

/-- **A curve continuous on `[a, b]` with values in `Lᵖ` has a jointly measurable
representative.** -/
theorem exists_measurable_uncurry_of_continuousOn {q : ℝ≥0∞}
    [Fact (1 ≤ q)] {W : ℝ → Lp E q μ} {a b : ℝ} (hab : a ≤ b) (hW : ContinuousOn W (Icc a b)) :
    ∃ w : ℝ → X → E, Measurable (Function.uncurry w) ∧ ∀ s ∈ Icc a b, w s =ᵐ[μ] W s := by
  have huc : UniformContinuous fun s : ℝ ↦ W (projIcc a b hab s) :=
    (CompactSpace.uniformContinuous_of_continuous
      (continuousOn_iff_continuous_domRestrict.1 hW)).comp
      (LipschitzWith.projIcc hab).uniformContinuous
  obtain ⟨w, hw, hws⟩ := exists_measurable_uncurry_of_uniformContinuous huc
  exact ⟨w, hw, fun s hs ↦ by simpa [projIcc_of_mem hab hs] using hws s⟩

/-- **The integral of a curve in `L²(T³; ℂ³)` is computed pointwise**: if `F` is continuous on the
interval of integration and `f` is a jointly measurable representative of it, then
`(∫ F(s) ds)(x) = ∫ f(s, x) ds` for almost every `x`. -/
theorem intervalIntegral_literalC3L2_coe_ae {F : ℝ → LiteralC3L2} {f : ℝ → Torus 3 → C3}
    {a b : ℝ} (hF : ContinuousOn F (uIcc a b)) (hf : Measurable (Function.uncurry f))
    (hfF : ∀ s ∈ uIcc a b, f s =ᵐ[volume] F s) :
    ((∫ s in a..b, F s : LiteralC3L2) : Torus 3 → C3) =ᵐ[volume] fun x ↦ ∫ s in a..b, f s x := by
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hF
  have hvol : (volume : Measure (Torus 3)) univ = 1 := by
    rw [volume_pi, Measure.pi_univ]
    simp
  have hmem : ∀ᵐ s ∂(volume.restrict (Ι a b)), s ∈ uIcc a b :=
    (ae_restrict_mem measurableSet_uIoc).mono fun s hs ↦ uIoc_subset_uIcc hs
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ι a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, uIoc]; exact measure_Ioc_lt_top⟩
  -- `f` is integrable on the product
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Ι a b)).prod (volume : Measure (Torus 3))) := by
    rw [integrable_prod_iff hf.aestronglyMeasurable]
    refine ⟨hmem.mono fun s hs ↦
      (((Lp.memLp (F s)).integrable one_le_two).congr (hfF s hs).symm), ?_⟩
    refine Integrable.mono' (integrable_const (1 + C ^ 2))
      hf.stronglyMeasurable.norm.integral_prod_right.aestronglyMeasurable
      (hmem.mono fun s hs ↦ ?_)
    have h1 : ∫ x, ‖Function.uncurry f (s, x)‖ = ∫ x, ‖(F s : Torus 3 → C3) x‖ :=
      integral_congr_ae ((hfF s hs).mono fun x hx ↦ by simp only [Function.uncurry_apply_pair, hx])
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), h1]
    calc ∫ x, ‖(F s : Torus 3 → C3) x‖ ≤ ∫ x, (1 + ‖(F s : Torus 3 → C3) x‖ ^ 2) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            ((integrable_const _).add (integrable_sq_norm_literalC3L2 (F s)))
            (ae_of_all _ fun x ↦ by
              have := sq_nonneg (‖(F s : Torus 3 → C3) x‖ - 1)
              have := norm_nonneg ((F s : Torus 3 → C3) x)
              dsimp only
              nlinarith)
      _ = 1 + ‖F s‖ ^ 2 := by
          rw [integral_add (integrable_const _) (integrable_sq_norm_literalC3L2 (F s)),
            ← sq_norm_literalC3L2_eq_integral]
          simp [Measure.real, hvol]
      _ ≤ 1 + C ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) (hC s hs) 2
          linarith
  -- the integrals over measurable sets agree
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ ((Lp.memLp _).integrable one_le_two)
    ?_ fun A hA hAv ↦ ?_
  · rcases le_total a b with hab | hab
    · simp_rw [intervalIntegral.integral_of_le hab]
      rw [uIoc_of_le hab] at hint
      exact hint.integral_prod_right
    · simp_rw [intervalIntegral.integral_of_ge hab]
      rw [uIoc_of_ge hab] at hint
      exact hint.integral_prod_right.neg
  · refine ext_inner_left ℂ fun c ↦ ?_
    have hswap : ∫ x in A, ∫ s in a..b, f s x = ∫ s in a..b, ∫ x in A, f s x :=
      (intervalIntegral_integral_swap (hint.mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self))).symm
    have hFi : IntervalIntegrable F volume a b := hF.intervalIntegrable
    have hgi : IntervalIntegrable (fun s ↦ ∫ x in A, f s x) volume a b := by
      rw [intervalIntegrable_iff]
      exact (hint.mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self)).integral_prod_left
    rw [hswap, ← L2.inner_indicatorConstLp_eq_inner_setIntegral ℂ hA hAv.ne c]
    have e1 := (innerSL ℂ (indicatorConstLp 2 hA hAv.ne c)).intervalIntegral_comp_comm hFi
    have e2 := (innerSL ℂ c).intervalIntegral_comp_comm hgi
    simp only [innerSL_apply_apply] at e1 e2
    rw [← e1, ← e2]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    simp only [L2.inner_indicatorConstLp_eq_inner_setIntegral ℂ hA hAv.ne c]
    rw [integral_congr_ae (ae_restrict_of_ae (hfF s hs))]

end FastDynamo
