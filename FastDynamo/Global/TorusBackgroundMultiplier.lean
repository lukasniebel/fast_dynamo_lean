/-
Copyright (c) 2026 Lukas Niebel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FastDynamo.Analysis.TransverseChainRule
public import FastDynamo.Analysis.TransverseWeightedLeibniz
public import FastDynamo.Analysis.WeakLeibnizVelocity
public import FastDynamo.Global.BackgroundMultiplierScalarAlgebra
public import FastDynamo.Global.TorusGlobalVelocityGraph

/-!
# The background multiplier `β_n = F(s_n)`

`eq:background-multiplier` (in the proof of `prop:background-resolvent`) defines

`s_n(y) = Σ_m r_m ϑ(|y - p_m|/R_m)`,  `r_m = K_n/K_m = ℓ_m/ℓ_n`,  `β_n = F(s_n)`,
`F(s) = (s - 1)/(1 + s)²`.

* `backgroundRatioSum` is `s_n` as a function on the torus.  At most one summand is nonzero at each
  point, `s_n ≥ 0`, and `2πK_n (u^ax)_3 = τ s_n` for the added axial velocity of
  `eq:axial-offset` (`two_pi_fourierIndex_mul_axialOffsetGlobalTorus`).
* `backgroundRatioSumW1Inf` is `s_n` as an element of `W^{1,∞}(T²)`: it is `2πK_n (u^ax)_3` for
  `τ = 1`, and `u^ax` is Lipschitz (`axialGlobalW1Inf`).  Moreover
  `|∂_j s_n| ≤ ‖ϑ'‖_∞ R_0/ℓ_n`.
* `backgroundMultiplier` is `β_n = F(s_n)`, by the chain rule in `W^{1,∞}`
  (`TransverseScalarW1Inf.comp`), so `∂_j β_n = F'(s_n) ∂_j s_n`.

The bounds `eq:background-multiplier-bounds` follow from `|F| ≤ 1` and `|F'| ≤ 3` on `[0, ∞)`:
`|β_n| ≤ 1` and `|∂_j β_n| ≤ 3 ‖ϑ'‖_∞ R_0/ℓ_n`, i.e.
`√ε ‖∇_⊥ β_n‖_∞ ≤ 3√2 ‖ϑ'‖_∞ √δ_+ d(K_0)` once `√ε ≤ √δ_+ ℓ_n` and
`d(K_0) = sup_m ℓ_m/R_m = R_0`.  Neither `s_n` nor `β_n` depends on `τ`.
-/

@[expose] public section

namespace FastDynamo

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace ScaleFamily

variable {p : LocalSeedParameters} {r : ScaleRatios p}

/-- The paper's ratio `r_m = K_n/K_m = ℓ_m/ℓ_n` (proof of `prop:background-resolvent`). -/
def cellRatio (f : ScaleFamily r) (n m : ℕ) : ℝ := f.ell m / f.ell n

/-- Ratios are positive. -/
theorem cellRatio_pos (f : ScaleFamily r) (n m : ℕ) : 0 < f.cellRatio n m :=
  div_pos (f.ell_pos m) (f.ell_pos n)

/-- Ratios are nonnegative. -/
theorem cellRatio_nonneg (f : ScaleFamily r) (n m : ℕ) : 0 ≤ f.cellRatio n m :=
  (f.cellRatio_pos n m).le

/-- The selected cell has ratio one, so `s_n = 1` and `β_n = F(1) = 0` on its own core. -/
@[simp] theorem cellRatio_self (f : ScaleFamily r) (n : ℕ) : f.cellRatio n n = 1 :=
  div_self (f.ell_pos n).ne'

/-- The ratios are summable: `Σ_m r_m = (Σ_m ℓ_m)/ℓ_n`. -/
theorem summable_cellRatio (f : ScaleFamily r) (n : ℕ) :
    Summable (f.cellRatio n) := by
  have h : f.cellRatio n = fun m ↦ (f.ell n)⁻¹ * f.ell m := by
    funext m
    rw [cellRatio, div_eq_inv_mul]
  rw [h]
  exact f.summable_ell.mul_left _

/-- `r_m / R_m = R_m / ℓ_n`, the quantity `d(K_0)/ℓ_n` of the gradient bound
(`eq:background-multiplier-bounds`). -/
theorem cellRatio_div_bufferRadius (f : ScaleFamily r) (n m : ℕ) :
    f.cellRatio n m / f.bufferRadius m = f.bufferRadius m / f.ell n := by
  have hR := f.bufferRadius_pos m
  have hl := f.ell_pos n
  rw [cellRatio]
  field_simp
  nlinarith [f.bufferRadius_sq m]

/-- `r_m / R_m ≤ R_0 / ℓ_n`: the paper's `d(K_0) = sup_m ℓ_m/R_m = √ℓ_0`. -/
theorem cellRatio_div_bufferRadius_le (f : ScaleFamily r) (n m : ℕ) :
    f.cellRatio n m / f.bufferRadius m ≤ f.bufferRadius 0 / f.ell n := by
  rw [f.cellRatio_div_bufferRadius n m, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (f.bufferRadius_le_bufferRadius_zero m)
    (inv_nonneg.mpr (f.ell_pos n).le)

/-- **`s_n = (2πK_n/τ)(u^ax)_3`**, at the level of amplitudes:
`2πK_n a_m = τ r_m` (the paper's `2πK_n ℓ_m = 2π r_m` before
`eq:background-local-coefficients`; with `ℓ_m = k_*/K_m` it reads `2πK_n ℓ_m = N r_m`). -/
theorem axialAmplitude_eq_tau_mul_cellRatio (f : ScaleFamily r) (tau : ℝ)
    (n m : ℕ) :
    2 * Real.pi * (f.fourierIndex n : ℝ) * f.axialAmplitude tau m =
      tau * f.cellRatio n m := by
  have hmatch := f.axial_wavenumber_match n
  have hwave : p.wavenumber ≠ 0 := p.wavenumber_pos.ne'
  have hell : f.ell n ≠ 0 := (f.ell_pos n).ne'
  rw [axialAmplitude, cellRatio]
  field_simp
  linear_combination (tau * f.ell m) * hmatch

namespace TorusCellPlacement

open FullVelocityConcrete

variable {h : PonomarenkoSmoothingWidth} (P : TorusCellPlacement (r := r) (1 + (h : ℝ)))

/-! ## The sum `s_n` -/

/-- The cut-off `ϑ(|y - p_m|/R_m)` of cell `m` on the torus. -/
def axialCellCutoffTorus (m : ℕ) : TransverseTorus → ℝ :=
  P.torusPeriodizedExtension m (P.axialCellCutoff m)

/-- The cut-off takes values in `[0, 1]`. -/
theorem axialCellCutoffTorus_mem_Icc (m : ℕ) (q : TransverseTorus) :
    P.axialCellCutoffTorus m q ∈ Icc (0 : ℝ) 1 := by
  classical
  by_cases hq : q ∈ P.torusBufferDisk m
  · rw [axialCellCutoffTorus, torusPeriodizedExtension, dite_eq_left hq]
    exact P.axialCellCutoff_mem_Icc m _
  · rw [axialCellCutoffTorus,
      P.torusPeriodizedExtension_eq_zero_of_not_mem_torusBufferDisk m _ hq]
    exact ⟨le_rfl, zero_le_one⟩

/-- **`s_n(y) = Σ_m r_m ϑ(|y - p_m|/R_m)`** (`eq:background-multiplier`). -/
def backgroundRatioSum (n : ℕ) (q : TransverseTorus) : ℝ :=
  ∑' m : ℕ, P.scaleFamily.cellRatio n m * P.axialCellCutoffTorus m q

/-- The terms of `s_n` are dominated by the summable ratios. -/
theorem summable_backgroundRatioSum (n : ℕ) (q : TransverseTorus) :
    Summable fun m : ℕ ↦ P.scaleFamily.cellRatio n m * P.axialCellCutoffTorus m q :=
  (P.scaleFamily.summable_cellRatio n).of_nonneg_of_le
    (fun m ↦ mul_nonneg (P.scaleFamily.cellRatio_nonneg n m)
      (P.axialCellCutoffTorus_mem_Icc m q).1)
    (fun m ↦ mul_le_of_le_one_right (P.scaleFamily.cellRatio_nonneg n m)
      (P.axialCellCutoffTorus_mem_Icc m q).2)

/-- `0 ≤ s_n ≤ Σ_m r_m`. -/
theorem backgroundRatioSum_mem_Icc (n : ℕ) (q : TransverseTorus) :
    P.backgroundRatioSum n q ∈ Icc (0 : ℝ) (∑' m : ℕ, P.scaleFamily.cellRatio n m) :=
  ⟨tsum_nonneg fun m ↦ mul_nonneg (P.scaleFamily.cellRatio_nonneg n m)
      (P.axialCellCutoffTorus_mem_Icc m q).1,
    Summable.tsum_le_tsum
      (fun m ↦ mul_le_of_le_one_right (P.scaleFamily.cellRatio_nonneg n m)
        (P.axialCellCutoffTorus_mem_Icc m q).2)
      (P.summable_backgroundRatioSum n q) (P.scaleFamily.summable_cellRatio n)⟩

/-- The axial coordinate of the added axial velocity of cell `m` is `a_m ϑ(|y - p_m|/R_m)`. -/
theorem axialOffsetTorus_apply_two (tau : ℝ) (m : ℕ) (q : TransverseTorus) :
    P.axialOffsetTorus tau m q 2 =
      P.scaleFamily.axialAmplitude tau m * P.axialCellCutoffTorus m q := by
  classical
  by_cases hq : q ∈ P.torusBufferDisk m
  · rw [axialOffsetTorus, axialCellCutoffTorus, torusPeriodizedExtension,
      torusPeriodizedExtension, dite_eq_left hq, dite_eq_left hq]
    simp [axialOffsetEuclidean]
  · rw [P.axialOffsetTorus_eq_zero_of_not_mem_buffer tau m hq, axialCellCutoffTorus,
      P.torusPeriodizedExtension_eq_zero_of_not_mem_torusBufferDisk m _ hq]
    simp

/-- The axial coordinate of the added axial velocity is `Σ_m a_m ϑ(|y - p_m|/R_m)`. -/
theorem axialOffsetGlobalTorus_apply_two (tau : ℝ) (q : TransverseTorus) :
    P.axialOffsetGlobalTorus tau q 2 =
      ∑' m : ℕ, P.scaleFamily.axialAmplitude tau m * P.axialCellCutoffTorus m q := by
  by_cases hb : ∃ k : ℕ, q ∈ P.torusBufferDisk k
  · obtain ⟨k, hk⟩ := hb
    rw [P.axialOffsetGlobalTorus_eq_cell_of_mem_buffer tau hk, P.axialOffsetTorus_apply_two]
    symm
    apply tsum_eq_single k
    intro m hmk
    rw [← P.axialOffsetTorus_apply_two, P.axialOffsetTorus_eq_zero_on_other_buffer tau hmk hk]
    simp
  · push Not at hb
    rw [P.axialOffsetGlobalTorus_eq_zero_of_outside_buffers tau hb]
    have hterm : ∀ m : ℕ,
        P.scaleFamily.axialAmplitude tau m * P.axialCellCutoffTorus m q = 0 := fun m ↦ by
      rw [← P.axialOffsetTorus_apply_two,
        P.axialOffsetTorus_eq_zero_of_not_mem_buffer tau m (hb m)]
      simp
    simp [hterm]

/-- **`2πK_n (u^ax)_3 = τ s_n`** (`eq:axial-offset` and `eq:background-multiplier`). -/
theorem two_pi_fourierIndex_mul_axialOffsetGlobalTorus (tau : ℝ) (n : ℕ)
    (q : TransverseTorus) :
    2 * Real.pi * (P.scaleFamily.fourierIndex n : ℝ) * P.axialOffsetGlobalTorus tau q 2 =
      tau * P.backgroundRatioSum n q := by
  rw [P.axialOffsetGlobalTorus_apply_two, backgroundRatioSum, ← tsum_mul_left (a := tau),
    ← tsum_mul_left (a := 2 * Real.pi * (P.scaleFamily.fourierIndex n : ℝ))]
  refine tsum_congr fun m ↦ ?_
  rw [← mul_assoc, P.scaleFamily.axialAmplitude_eq_tau_mul_cellRatio tau n m, mul_assoc]

/-! ## `s_n` as an element of `W^{1,∞}(T²)` -/

/-- The factor `2πK_n` in `s_n = 2πK_n (u^ax)_3` for `τ = 1`. -/
def axialPhase (n : ℕ) : ℂ :=
  ((2 * Real.pi * (P.scaleFamily.fourierIndex n : ℝ) : ℝ) : ℂ)

/-- `2πK_n (u^ax)_3 = s_n` for `τ = 1`, as an essentially bounded field. -/
private theorem axialPhase_smul_value_coe_ae (n : ℕ) :
    (P.axialPhase n • transverseW1InfComplexValueCoordLInf 2 (axialGlobalW1Inf P zero_le_one) :
        TransverseScalarLInf)
      =ᵐ[transverseMeasure] fun q ↦ ((P.backgroundRatioSum n q : ℝ) : ℂ) := by
  filter_upwards [Lp.coeFn_smul (P.axialPhase n)
      (transverseW1InfComplexValueCoordLInf 2 (axialGlobalW1Inf P zero_le_one)),
    axialGlobalW1Inf_valueCoord_coe_ae P zero_le_one 2] with q hsmul hcoord
  have h := P.two_pi_fourierIndex_mul_axialOffsetGlobalTorus 1 n q
  rw [one_mul] at h
  rw [hsmul, Pi.smul_apply, hcoord, ← h, axialPhase, smul_eq_mul, ← Complex.ofReal_mul]

/-- **`s_n ∈ W^{1,∞}(T²)`** (proof of `prop:background-resolvent`): it is `2πK_n (u^ax)_3` for
`τ = 1`, and the added axial velocity `u^ax`, a sum of cells with disjoint supports and uniformly
bounded gradients, is Lipschitz (`axialGlobalW1Inf`). -/
def backgroundRatioSumW1Inf (n : ℕ) : TransverseScalarW1Inf where
  value := P.axialPhase n •
    transverseW1InfComplexValueCoordLInf 2 (axialGlobalW1Inf P zero_le_one)
  grad j := P.axialPhase n •
    transverseW1InfComplexDerivCoordLInf j 2 (axialGlobalW1Inf P zero_le_one)
  value_isReal := by
    filter_upwards [P.axialPhase_smul_value_coe_ae n] with q hq
    rw [hq, Complex.conj_ofReal]
  hasFourierDeriv j ν := by
    rw [map_smul, map_smul, map_smul, map_smul,
      transverseW1InfCoord_hasScalarFourierDerivative (axialGlobalW1Inf P zero_le_one) j 2 ν,
      smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- The value of `backgroundRatioSumW1Inf` is `s_n`. -/
theorem backgroundRatioSumW1Inf_value_coe_ae (n : ℕ) :
    ((P.backgroundRatioSumW1Inf n).value : TransverseTorus → ℂ)
      =ᵐ[transverseMeasure] fun q ↦ ((P.backgroundRatioSum n q : ℝ) : ℂ) :=
  P.axialPhase_smul_value_coe_ae n

/-- **`|∂_j s_n| ≤ ‖ϑ'‖_∞ R_0/ℓ_n`**, the paper's `C d(K_0)/ℓ_n`: the derivatives of the
summands have disjoint supports and `r_m/R_m = R_m/ℓ_n ≤ R_0/ℓ_n`. -/
theorem norm_backgroundRatioSumW1Inf_grad_le (n : ℕ) (j : Fin 2) :
    ∀ᵐ q ∂transverseMeasure, ‖(P.backgroundRatioSumW1Inf n).grad j q‖ ≤
      (axialPlateauLipschitzConstant : ℝ) *
        (P.scaleFamily.bufferRadius 0 / P.scaleFamily.ell n) := by
  have hK : (0 : ℝ) ≤ 2 * Real.pi * (P.scaleFamily.fourierIndex n : ℝ) := by positivity
  filter_upwards [Lp.coeFn_smul (P.axialPhase n)
      (transverseW1InfComplexDerivCoordLInf j 2 (axialGlobalW1Inf P zero_le_one)),
    axialGlobalW1Inf_derivCoord_coe_ae P zero_le_one j 2] with q hsmul hcoord
  have hnorm : ‖(P.backgroundRatioSumW1Inf n).grad j q‖ =
      2 * Real.pi * (P.scaleFamily.fourierIndex n : ℝ) *
        |P.axialOffsetGlobalTorusDerivative 1 j q 2| := by
    refine (congrArg norm hsmul).trans ?_
    rw [Pi.smul_apply, hcoord, norm_smul, axialPhase, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hK]
  have hbound : 0 ≤ (axialPlateauLipschitzConstant : ℝ) *
      (P.scaleFamily.bufferRadius 0 / P.scaleFamily.ell n) :=
    mul_nonneg (NNReal.coe_nonneg _)
      (div_nonneg (P.scaleFamily.bufferRadius_pos 0).le (P.scaleFamily.ell_pos n).le)
  rw [hnorm]
  by_cases hb : ∃ k : ℕ, q ∈ P.torusBufferDisk k
  · obtain ⟨k, hk⟩ := hb
    rw [P.axialOffsetGlobalTorusDerivative_eq_cell_of_mem_buffer 1 hk]
    have hcell : |P.axialOffsetTorusDerivative 1 k j q 2| ≤
        (axialPlateauLipschitzConstant : ℝ) * P.scaleFamily.axialGradientScale 1 k :=
      (PiLp.norm_apply_le _ 2).trans (P.norm_axialOffsetTorusDerivative_le zero_le_one k j q)
    have hscale : 2 * Real.pi * (P.scaleFamily.fourierIndex n : ℝ) *
        P.scaleFamily.axialGradientScale 1 k =
          P.scaleFamily.cellRatio n k / P.scaleFamily.bufferRadius k := by
      rw [ScaleFamily.axialGradientScale, ← mul_div_assoc,
        P.scaleFamily.axialAmplitude_eq_tau_mul_cellRatio 1 n k, one_mul]
    calc 2 * Real.pi * (P.scaleFamily.fourierIndex n : ℝ) *
          |P.axialOffsetTorusDerivative 1 k j q 2|
        ≤ 2 * Real.pi * (P.scaleFamily.fourierIndex n : ℝ) *
            ((axialPlateauLipschitzConstant : ℝ) * P.scaleFamily.axialGradientScale 1 k) :=
          mul_le_mul_of_nonneg_left hcell hK
      _ = (axialPlateauLipschitzConstant : ℝ) *
            (P.scaleFamily.cellRatio n k / P.scaleFamily.bufferRadius k) := by
          rw [← hscale]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (P.scaleFamily.cellRatio_div_bufferRadius_le n k)
          (NNReal.coe_nonneg _)
  · push Not at hb
    rw [P.axialOffsetGlobalTorusDerivative_eq_zero_of_outside_buffers 1 hb j]
    simpa using hbound

/-- The values of `s_n` lie in `[0, Σ_m r_m]`. -/
theorem backgroundRatioSumW1Inf_value_mem_Icc (n : ℕ) :
    ∀ᵐ q ∂transverseMeasure, ((P.backgroundRatioSumW1Inf n).value q).re ∈
      Icc (0 : ℝ) (∑' m : ℕ, P.scaleFamily.cellRatio n m) := by
  filter_upwards [P.backgroundRatioSumW1Inf_value_coe_ae n] with q hq
  rw [hq, Complex.ofReal_re]
  exact P.backgroundRatioSum_mem_Icc n q

/-! ## The multiplier `β_n` -/

/-- `F'` is continuous on `[0, b]`. -/
theorem continuousOn_backgroundMultiplierDeriv (b : ℝ) :
    ContinuousOn backgroundMultiplierDeriv (Icc 0 b) :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦
    pow_ne_zero 3 (by linarith [ht.1] : 0 < 1 + t).ne'

/-- **The background multiplier `β_n = F(s_n)`** of `eq:background-multiplier`
(proof of `prop:background-resolvent`), as a scalar periodic `W^{1,∞}` field: the composition of
`s_n ∈ W^{1,∞}(T²)` with `F(s) = (s - 1)/(1 + s)²`. -/
def backgroundMultiplier (n : ℕ) : TransverseScalarW1Inf :=
  (P.backgroundRatioSumW1Inf n).comp
    (tsum_nonneg fun m ↦ P.scaleFamily.cellRatio_nonneg n m)
    (P.backgroundRatioSumW1Inf_value_mem_Icc n)
    (F := backgroundMultiplierF) (F' := backgroundMultiplierDeriv)
    (fun _t ht ↦ hasDerivAt_backgroundMultiplierF (by linarith [ht.1]))
    (continuousOn_backgroundMultiplierDeriv _)

/-- **`β_n = F(s_n)`** almost everywhere. -/
theorem backgroundMultiplier_value_coe_ae (n : ℕ) :
    ((P.backgroundMultiplier n).value : TransverseTorus → ℂ)
      =ᵐ[transverseMeasure]
        fun q ↦ ((backgroundMultiplierF (P.backgroundRatioSum n q) : ℝ) : ℂ) := by
  have hcomp : ((P.backgroundMultiplier n).value : TransverseTorus → ℂ) =ᵐ[transverseMeasure]
      fun q ↦ ((backgroundMultiplierF ((P.backgroundRatioSumW1Inf n).value q).re : ℝ) : ℂ) :=
    TransverseScalarW1Inf.comp_value_coe_ae _ _ _ _ _
  filter_upwards [hcomp, P.backgroundRatioSumW1Inf_value_coe_ae n] with q hq hs
  rw [hq, hs, Complex.ofReal_re]

/-- **`∂_j β_n = F'(s_n) ∂_j s_n`** almost everywhere. -/
theorem backgroundMultiplier_grad_coe_ae (n : ℕ) (j : Fin 2) :
    ((P.backgroundMultiplier n).grad j : TransverseTorus → ℂ)
      =ᵐ[transverseMeasure]
        fun q ↦ ((backgroundMultiplierDeriv (P.backgroundRatioSum n q) : ℝ) : ℂ) *
          (P.backgroundRatioSumW1Inf n).grad j q := by
  have hcomp : ((P.backgroundMultiplier n).grad j : TransverseTorus → ℂ) =ᵐ[transverseMeasure]
      fun q ↦ ((backgroundMultiplierDeriv ((P.backgroundRatioSumW1Inf n).value q).re : ℝ) : ℂ) *
        (P.backgroundRatioSumW1Inf n).grad j q :=
    TransverseScalarW1Inf.comp_grad_coe_ae _ _ _ _ _ j
  filter_upwards [hcomp, P.backgroundRatioSumW1Inf_value_coe_ae n] with q hq hs
  rw [hq, hs, Complex.ofReal_re]

/-- **`|β_n| ≤ 1`** (`eq:background-multiplier-bounds`). -/
theorem norm_backgroundMultiplier_value_le_one (n : ℕ) :
    ‖(P.backgroundMultiplier n).value‖ ≤ 1 := by
  apply TransverseScalarW1Inf.norm_value_le_one_of_ae_bound
  filter_upwards [P.backgroundMultiplier_value_coe_ae n] with q hq
  rw [hq, Complex.norm_real, Real.norm_eq_abs]
  exact abs_backgroundMultiplierF_le_one (P.backgroundRatioSum_mem_Icc n q).1

/--
**`√ε ‖∇_⊥ β_n‖_∞ ≤ C √δ_+ d(K_0)`** (`eq:background-multiplier-bounds`), in the `gradSupNormSq`
form consumed by `eq:background-coercivity`:

`Σ_j ‖∂_j β_n‖_∞² ≤ 2 (3 ‖ϑ'‖_∞ R_0/ℓ_n)²`,

from `∂_j β_n = F'(s_n) ∂_j s_n` and `|F'| ≤ 3` on `[0, ∞)`.
Multiplying by `ε = δ_n ℓ_n²` and using `R_0 = d(K_0)` gives
`ε ‖∇β_n‖_∞² ≤ 18 ‖ϑ'‖_∞² δ_+ d(K_0)²`, i.e. `C = 3√2 ‖ϑ'‖_∞`.
-/
theorem gradSupNormSq_backgroundMultiplier_le (n : ℕ) :
    (P.backgroundMultiplier n).gradSupNormSq ≤
      2 * (3 * (axialPlateauLipschitzConstant : ℝ) *
        (P.scaleFamily.bufferRadius 0 / P.scaleFamily.ell n)) ^ 2 := by
  have h0 : (0 : ℝ) ≤ P.scaleFamily.bufferRadius 0 / P.scaleFamily.ell n :=
    div_nonneg (P.scaleFamily.bufferRadius_pos 0).le (P.scaleFamily.ell_pos n).le
  apply TransverseScalarW1Inf.gradSupNormSq_le_of_ae_bound _ (by positivity)
  intro j
  filter_upwards [P.backgroundMultiplier_grad_coe_ae n j,
    P.norm_backgroundRatioSumW1Inf_grad_le n j] with q hq hs
  rw [hq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul
    (abs_backgroundMultiplierDeriv_le_three (P.backgroundRatioSum_mem_Icc n q).1) hs
    (norm_nonneg _) (by norm_num)

end TorusCellPlacement

end ScaleFamily

end

end FastDynamo
