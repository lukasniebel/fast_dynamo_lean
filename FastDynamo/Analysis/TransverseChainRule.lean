/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Analysis.TransverseWeightedDiffusion
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# The chain rule in `W^{1,∞}(T²)`

If `s ∈ W^{1,∞}(T²; ℝ)` takes values in `[a, b]` and `F` is continuously differentiable on
`[a, b]`, then `F(s) ∈ W^{1,∞}(T²)` and `∂_j F(s) = F'(s) ∂_j s`
(`HasTransverseScalarFourierDerivative.comp_real`, bundled as `TransverseScalarW1Inf.comp`).
§6 of the paper uses it for `β_n = F(s_n)`, `F(s) = (s - 1)/(1 + s)²`
(`eq:background-multiplier`, `eq:background-multiplier-bounds`).

The proof takes the rule for polynomials from the weak Leibniz rule, approximates `F` and `F'`
uniformly on `[a, b]` by a polynomial and its derivative (Weierstrass), and passes to the limit in
the weak derivative, which is closed in `L² × L²`.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped ENNReal Topology

/-! ## Approximation in `C¹([a, b])` by polynomials -/

/-- Every real polynomial has a polynomial primitive. -/
theorem exists_derivative_eq (q : ℝ[X]) : ∃ p : ℝ[X], derivative p = q := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    obtain ⟨p₁, rfl⟩ := h₁
    obtain ⟨p₂, rfl⟩ := h₂
    exact ⟨p₁ + p₂, derivative_add⟩
  | monomial n c =>
    refine ⟨monomial (n + 1) (c / (n + 1)), ?_⟩
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [derivative_monomial, Nat.add_sub_cancel]
    push_cast
    rw [div_mul_cancel₀ c hn]

/-- A continuously differentiable function on `[a, b]` is a limit of polynomials, uniformly
together with the derivatives. -/
theorem exists_polynomial_near_deriv {a b : ℝ} (hab : a ≤ b) {F F' : ℝ → ℝ}
    (hF : ∀ t ∈ Icc a b, HasDerivAt F (F' t) t) (hF' : ContinuousOn F' (Icc a b))
    {η : ℝ} (hη : 0 < η) :
    ∃ p : ℝ[X], ∀ t ∈ Icc a b,
      |p.eval t - F t| ≤ η ∧ |(derivative p).eval t - F' t| ≤ η := by
  have hlen : 0 < 1 + (b - a) := by linarith
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn a b F' hF' (η / (1 + (b - a)))
    (by positivity)
  obtain ⟨p₀, hp₀⟩ := exists_derivative_eq q
  refine ⟨p₀ + C (F a - p₀.eval a), fun t ht ↦ ?_⟩
  have hsmall : η / (1 + (b - a)) ≤ η := div_le_self hη.le (by linarith)
  have hderiv : derivative (p₀ + C (F a - p₀.eval a)) = q := by
    rw [derivative_add, derivative_C, add_zero, hp₀]
  rw [hderiv]
  refine ⟨?_, (hq t ht).le.trans hsmall⟩
  have hdiff : ∀ x ∈ Icc a b, HasDerivWithinAt
      (fun x ↦ (p₀ + C (F a - p₀.eval a)).eval x - F x) (q.eval x - F' x) (Icc a b) x :=
    fun x hx ↦ by
      have hp := (p₀ + C (F a - p₀.eval a)).hasDerivAt x
      rw [hderiv] at hp
      exact (hp.sub (hF x hx)).hasDerivWithinAt
  have hbound := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hdiff
    (fun x hx ↦ (Real.norm_eq_abs _).le.trans (hq x hx).le) (left_mem_Icc.2 hab) ht
  have hzero : (p₀ + C (F a - p₀.eval a)).eval a - F a = 0 := by
    rw [eval_add, eval_C]
    ring
  rw [hzero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 ht.1 : 0 ≤ t - a)] at hbound
  refine hbound.trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hlen]
  nlinarith [ht.2]

/-! ## The chain rule -/

/-- A constant has weak derivative zero. -/
theorem hasTransverseScalarFourierDerivative_const (j : Fin 2) (c : ℂ) :
    HasTransverseScalarFourierDerivative j (c • transverseMonomialL2 0) 0 := by
  intro n
  rw [map_zero, map_smul]
  by_cases hn : n = 0
  · subst hn
    simp [transverseFourierDerivMultiplier]
  · have h : transverseScalarCoeffCLM n (transverseMonomialL2 0) = 0 := by
      change (transverseScalarFourierBasis.repr (transverseScalarFourierBasis 0)) n = 0
      rw [HilbertBasis.repr_self]
      simp [hn]
    rw [h, smul_zero, mul_zero]

section ChainRule

variable {j : Fin 2} {s ds : TransverseScalarLInf} {σ : TransverseTorus → ℝ} {a b : ℝ}

/-- For continuous `φ` the function `φ(s)` is in `L²`. -/
private theorem memLp_comp (hσ : (s : TransverseTorus → ℂ) =ᵐ[transverseMeasure] fun x ↦ (σ x : ℂ))
    (hmem : ∀ᵐ x ∂transverseMeasure, σ x ∈ Icc a b) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    MemLp (fun x ↦ ((φ (σ x) : ℝ) : ℂ)) 2 transverseMeasure := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hφ.continuousOn
  have hmeas : AEStronglyMeasurable (fun x ↦ ((φ (σ x) : ℝ) : ℂ)) transverseMeasure := by
    have h : AEStronglyMeasurable (fun x ↦ ((φ (s x).re : ℝ) : ℂ)) transverseMeasure :=
      (Complex.continuous_ofReal.comp (hφ.comp Complex.continuous_re)).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable s)
    refine h.congr ?_
    filter_upwards [hσ] with x hx
    rw [hx, Complex.ofReal_re]
  refine MemLp.of_bound hmeas M ?_
  filter_upwards [hmem] with x hx
  rw [Complex.norm_real]
  exact hM _ hx

/-- The chain rule for polynomials, from the weak Leibniz rule. -/
private theorem hasDeriv_polynomial_comp
    (hs : HasTransverseScalarFourierDerivative j (transverseScalarLInfToL2 s)
      (transverseScalarLInfToL2 ds))
    (hσ : (s : TransverseTorus → ℂ) =ᵐ[transverseMeasure] fun x ↦ (σ x : ℂ))
    (hmem : ∀ᵐ x ∂transverseMeasure, σ x ∈ Icc a b) (p : ℝ[X]) :
    ∀ f df : TransverseScalarL2,
      (f : TransverseTorus → ℂ) =ᵐ[transverseMeasure] (fun x ↦ ((p.eval (σ x) : ℝ) : ℂ)) →
      (df : TransverseTorus → ℂ) =ᵐ[transverseMeasure]
        (fun x ↦ (((derivative p).eval (σ x) : ℝ) : ℂ) * ds x) →
      HasTransverseScalarFourierDerivative j f df := by
  have hexists : ∀ q : ℝ[X], ∃ g dg : TransverseScalarL2,
      ((g : TransverseTorus → ℂ) =ᵐ[transverseMeasure] fun x ↦ ((q.eval (σ x) : ℝ) : ℂ)) ∧
      ((dg : TransverseTorus → ℂ) =ᵐ[transverseMeasure]
        fun x ↦ (((derivative q).eval (σ x) : ℝ) : ℂ) * ds x) := fun q ↦ by
    have h := memLp_comp hσ hmem q.continuous
    have hd := memLp_comp hσ hmem (derivative q).continuous
    refine ⟨h.toLp _, scalarMulTransverse ds (hd.toLp _), h.coeFn_toLp, ?_⟩
    filter_upwards [scalarMulTransverse_coe_ae ds (hd.toLp _), hd.coeFn_toLp] with x hx hx'
    rw [hx, hx', mul_comm]
  induction p using Polynomial.induction_on with
  | C c =>
    intro f df hf hdf
    have hf' : f = (c : ℂ) • transverseMonomialL2 0 := by
      apply Lp.ext
      filter_upwards [hf, Lp.coeFn_smul (c : ℂ) (transverseMonomialL2 0),
        transverseMonomialL2_coe_ae 0] with x hx hsmul hone
      rw [hx, hsmul, Pi.smul_apply, hone, UnitAddTorus.mFourier_zero, eval_C]
      simp
    have hdf' : df = 0 := by
      apply Lp.ext
      filter_upwards [hdf, Lp.coeFn_zero ℂ 2 transverseMeasure] with x hx hzero
      rw [hx, hzero, derivative_C, eval_zero]
      simp
    rw [hf', hdf']
    exact hasTransverseScalarFourierDerivative_const j c
  | add p q hp hq =>
    intro f df hf hdf
    obtain ⟨g₁, dg₁, hg₁, hdg₁⟩ := hexists p
    obtain ⟨g₂, dg₂, hg₂, hdg₂⟩ := hexists q
    have hf' : f = g₁ + g₂ := by
      apply Lp.ext
      filter_upwards [hf, Lp.coeFn_add g₁ g₂, hg₁, hg₂] with x hx hadd h₁ h₂
      rw [hx, hadd, Pi.add_apply, h₁, h₂, eval_add, Complex.ofReal_add]
    have hdf' : df = dg₁ + dg₂ := by
      apply Lp.ext
      filter_upwards [hdf, Lp.coeFn_add dg₁ dg₂, hdg₁, hdg₂] with x hx hadd h₁ h₂
      rw [hx, hadd, Pi.add_apply, h₁, h₂, derivative_add, eval_add, Complex.ofReal_add, add_mul]
    intro n
    rw [hf', hdf', map_add, map_add, hp g₁ dg₁ hg₁ hdg₁ n, hq g₂ dg₂ hg₂ hdg₂ n, mul_add]
  | monomial m c hp =>
    intro f df hf hdf
    obtain ⟨g, dg, hg, hdg⟩ := hexists (C c * X ^ m)
    have hleibniz := hasTransverseScalarDeriv_scalarMulTransverse hs (hp g dg hg hdg)
    have hf' : f = scalarMulTransverse s g := by
      apply Lp.ext
      filter_upwards [hf, scalarMulTransverse_coe_ae s g, hg, hσ] with x hx hmul hgx hsx
      rw [hx, hmul, hgx, hsx]
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      push_cast
      ring
    have hdf' : df = scalarMulTransverse ds g + scalarMulTransverse s dg := by
      apply Lp.ext
      filter_upwards [hdf, Lp.coeFn_add (scalarMulTransverse ds g) (scalarMulTransverse s dg),
        scalarMulTransverse_coe_ae ds g, scalarMulTransverse_coe_ae s dg, hg, hdg, hσ]
        with x hx hadd h₁ h₂ hgx hdgx hsx
      have hprod : (derivative (C c * X ^ (m + 1) : ℝ[X])).eval (σ x) =
          (C c * X ^ m : ℝ[X]).eval (σ x) + σ x * (derivative (C c * X ^ m : ℝ[X])).eval (σ x) := by
        have h : (C c * X ^ (m + 1) : ℝ[X]) = C c * X ^ m * X := by rw [pow_succ, mul_assoc]
        rw [h, derivative_mul, derivative_X, eval_add, eval_mul, eval_mul, eval_X, eval_one]
        ring
      rw [hx, hadd, Pi.add_apply, h₁, h₂, hgx, hdgx, hsx, hprod]
      push_cast
      ring
    rw [hf', hdf']
    exact hleibniz

/-- **The chain rule in `W^{1,∞}(T²)`.**  Let `s` be a real `L^∞` field with values in `[a, b]`
and weak derivative `ds ∈ L^∞`, and let `F` be differentiable on `[a, b]` with continuous
derivative `F'`.  Then `F'(s) ds` is the weak derivative of `F(s)`. -/
theorem HasTransverseScalarFourierDerivative.comp_real
    (hs : HasTransverseScalarFourierDerivative j (transverseScalarLInfToL2 s)
      (transverseScalarLInfToL2 ds))
    (hσ : (s : TransverseTorus → ℂ) =ᵐ[transverseMeasure] fun x ↦ (σ x : ℂ))
    (hab : a ≤ b) (hmem : ∀ᵐ x ∂transverseMeasure, σ x ∈ Icc a b)
    {F F' : ℝ → ℝ} (hF : ∀ t ∈ Icc a b, HasDerivAt F (F' t) t)
    (hF' : ContinuousOn F' (Icc a b)) {f df : TransverseScalarL2}
    (hf : (f : TransverseTorus → ℂ) =ᵐ[transverseMeasure] fun x ↦ ((F (σ x) : ℝ) : ℂ))
    (hdf : (df : TransverseTorus → ℂ) =ᵐ[transverseMeasure]
      fun x ↦ ((F' (σ x) : ℝ) : ℂ) * ds x) :
    HasTransverseScalarFourierDerivative j f df := by
  have hη : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k ↦ Nat.one_div_pos_of_nat
  choose p hp using fun k : ℕ ↦ exists_polynomial_near_deriv hab hF hF' (hη k)
  have hval := fun k ↦ memLp_comp hσ hmem (p k).continuous
  have hder := fun k ↦ memLp_comp hσ hmem (derivative (p k)).continuous
  have hdcoe : ∀ k, (scalarMulTransverse ds ((hder k).toLp _) : TransverseTorus → ℂ)
      =ᵐ[transverseMeasure] fun x ↦ (((derivative (p k)).eval (σ x) : ℝ) : ℂ) * ds x := fun k ↦ by
    filter_upwards [scalarMulTransverse_coe_ae ds ((hder k).toLp _), (hder k).coeFn_toLp]
      with x hx hx'
    rw [hx, hx', mul_comm]
  have hmass : (measureUnivNNReal transverseMeasure : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ = 1 := by
    simp [measureUnivNNReal]
  have hlim : ∀ c : ℝ, Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) * c) atTop (𝓝 0) := fun c ↦ by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const c
  refine HasTransverseScalarFourierDerivative.closed_of_tendsto_filter (l := atTop)
    (fseq := fun k ↦ (hval k).toLp _)
    (dfseq := fun k ↦ scalarMulTransverse ds ((hder k).toLp _))
    (fun k ↦ hasDeriv_polynomial_comp hs hσ hmem (p k) _ _ (hval k).coeFn_toLp (hdcoe k)) ?_ ?_
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) (hlim 1)
    refine (Lp.norm_le_of_ae_bound (C := 1 / ((k : ℝ) + 1)) (hη k).le ?_).trans
      (by rw [hmass, one_mul, mul_one])
    filter_upwards [Lp.coeFn_sub ((hval k).toLp _) f, (hval k).coeFn_toLp, hf, hmem]
      with x hsub hx hfx hmx
    rw [hsub, Pi.sub_apply, hx, hfx, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (hp k _ hmx).1
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) (hlim ‖ds‖)
    refine (Lp.norm_le_of_ae_bound (C := 1 / ((k : ℝ) + 1) * ‖ds‖) (by positivity) ?_).trans
      (by rw [hmass, one_mul])
    filter_upwards [Lp.coeFn_sub (scalarMulTransverse ds ((hder k).toLp _)) df, hdcoe k, hdf,
      hmem, ae_norm_transverseScalarLInf_le ds] with x hsub hx hdfx hmx hdsx
    rw [hsub, Pi.sub_apply, hx, hdfx, ← sub_mul, ← Complex.ofReal_sub, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hp k _ hmx).2 hdsx (norm_nonneg _) (hη k).le

end ChainRule

/-! ## Composition of a `W^{1,∞}` scalar with a `C¹` function -/

namespace TransverseScalarW1Inf

variable (s : TransverseScalarW1Inf) {a b : ℝ}

/-- The value of a real scalar field is its real part. -/
theorem value_eq_ofReal_re :
    (s.value : TransverseTorus → ℂ) =ᵐ[transverseMeasure] fun x ↦ ((s.value x).re : ℂ) := by
  filter_upwards [s.value_isReal] with x hx
  exact (Complex.conj_eq_iff_re.mp hx).symm

/-- `φ(s)` is essentially bounded when `φ` is continuous on an interval containing the values
of `s`. -/
theorem memLp_top_comp (hab : a ≤ b)
    (hmem : ∀ᵐ x ∂transverseMeasure, (s.value x).re ∈ Icc a b) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc a b)) :
    MemLp (fun x ↦ ((φ (s.value x).re : ℝ) : ℂ)) ∞ transverseMeasure := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hφ
  have hext : Continuous fun t ↦ φ (projIcc a b hab t) :=
    hφ.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t ↦
      (projIcc a b hab t).2
  have hmeas : AEStronglyMeasurable (fun x ↦ ((φ (s.value x).re : ℝ) : ℂ))
      transverseMeasure := by
    have h : AEStronglyMeasurable
        (fun x ↦ ((φ (projIcc a b hab (s.value x).re) : ℝ) : ℂ)) transverseMeasure :=
      (Complex.continuous_ofReal.comp (hext.comp Complex.continuous_re)).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable s.value)
    refine h.congr ?_
    filter_upwards [hmem] with x hx
    rw [projIcc_of_mem hab hx]
  refine memLp_top_of_bound hmeas M ?_
  filter_upwards [hmem] with x hx
  rw [Complex.norm_real]
  exact hM _ hx

/-- `φ(s) ∂_j s` is essentially bounded. -/
theorem memLp_top_comp_mul_grad (hab : a ≤ b)
    (hmem : ∀ᵐ x ∂transverseMeasure, (s.value x).re ∈ Icc a b) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc a b)) (j : Fin 2) :
    MemLp (fun x ↦ ((φ (s.value x).re : ℝ) : ℂ) * s.grad j x) ∞ transverseMeasure :=
  (s.memLp_top_comp hab hmem hφ).mul (Lp.memLp (s.grad j))

/-- **`F(s) ∈ W^{1,∞}(T²; ℝ)`** for `s ∈ W^{1,∞}(T²; ℝ)` with values in `[a, b]` and
`F ∈ C¹([a, b])`; its gradient is `F'(s) ∇s`. -/
def comp (hab : a ≤ b) (hmem : ∀ᵐ x ∂transverseMeasure, (s.value x).re ∈ Icc a b)
    {F F' : ℝ → ℝ} (hF : ∀ t ∈ Icc a b, HasDerivAt F (F' t) t)
    (hF' : ContinuousOn F' (Icc a b)) : TransverseScalarW1Inf where
  value := (s.memLp_top_comp hab hmem fun t ht ↦ (hF t ht).continuousAt.continuousWithinAt).toLp _
  grad j := (s.memLp_top_comp_mul_grad hab hmem hF' j).toLp _
  value_isReal := by
    filter_upwards [(s.memLp_top_comp hab hmem fun t ht ↦
      (hF t ht).continuousAt.continuousWithinAt).coeFn_toLp] with x hx
    rw [hx, Complex.conj_ofReal]
  hasFourierDeriv j :=
    (s.hasFourierDeriv j).comp_real s.value_eq_ofReal_re hab hmem hF hF'
      ((transverseScalarLInfToL2_coe_ae _).trans (MemLp.coeFn_toLp _))
      ((transverseScalarLInfToL2_coe_ae _).trans (MemLp.coeFn_toLp _))

variable (hab : a ≤ b) (hmem : ∀ᵐ x ∂transverseMeasure, (s.value x).re ∈ Icc a b)
    {F F' : ℝ → ℝ} (hF : ∀ t ∈ Icc a b, HasDerivAt F (F' t) t)
    (hF' : ContinuousOn F' (Icc a b))

/-- The value of `F(s)`. -/
theorem comp_value_coe_ae :
    ((s.comp hab hmem hF hF').value : TransverseTorus → ℂ) =ᵐ[transverseMeasure]
      fun x ↦ ((F (s.value x).re : ℝ) : ℂ) :=
  (s.memLp_top_comp hab hmem fun t ht ↦
    (hF t ht).continuousAt.continuousWithinAt).coeFn_toLp

/-- The gradient of `F(s)`: `∂_j F(s) = F'(s) ∂_j s`. -/
theorem comp_grad_coe_ae (j : Fin 2) :
    ((s.comp hab hmem hF hF').grad j : TransverseTorus → ℂ) =ᵐ[transverseMeasure]
      fun x ↦ ((F' (s.value x).re : ℝ) : ℂ) * s.grad j x :=
  (s.memLp_top_comp_mul_grad hab hmem hF' j).coeFn_toLp

end TransverseScalarW1Inf

end

end FastDynamo
